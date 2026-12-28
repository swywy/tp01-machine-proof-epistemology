#!/usr/bin/env python3
"""Inspect all public HTML files, their embedded data and both book PDFs locally."""
from collections import Counter
from html.parser import HTMLParser
from pathlib import Path
from urllib.parse import unquote, urlsplit
import argparse
import ipaddress
import json
import re
import unicodedata
from alignment import R, Z, embedded, need, read, digest


def external(href):
    parts = urlsplit(href)
    host = parts.hostname
    need(parts.scheme == 'https' and host and parts.username is None and parts.password is None and
         parts.port in (None,443) and '.' in host and not host.endswith(('.local', '.internal', '.test')) and
         not any(ord(c)<32 or c in '\\ ' for c in href), ('External URL',href))
    try:
        addr = ipaddress.ip_address(host)
    except ValueError:
        pass
    else:
        need(addr.is_global, ('Private address',host))
    need(not re.search(r'(?i)(?:^|&)(?:token|pass(?:word)?|key|access_token|auth|sig|x-amz-.+?)=',parts.query),host)
    return host


class Markup(HTMLParser):
    def __init__(self, html, inline=False):
        super().__init__(convert_charrefs=True)
        self.ids = set()
        self.links = []
        self.scripts = 0
        self.inline = inline
        self.feed(html)
        self.close()

    def handle_starttag(self, tag, attrs):
        need(tag not in ('iframe','embed','base','object','form','img','source','video','audio','link','frame'),tag)
        if tag == 'script':
            self.scripts += 1
            need(not self.inline and not attrs,'Nonlocal script or script in record')
        for k, v in attrs:
            need(not k.startswith('on') and k not in ('src','srcset','action','poster','xlink:href','ping') and
                 not (k=='http-equiv' and v.lower()=='refresh'), (k,v))
            if k=='id':
                need(v not in self.ids, ('Duplicate HTML ID',v))
                self.ids.add(v)
            if k=='href':
                need(tag=='a' and v, ('Not a link',tag,v))
                self.links.append(v)


def resolve_local(p, href, nav=None, full=None):
    parts = urlsplit(href)
    need(not parts.scheme and not parts.netloc and not parts.query and not parts.path.startswith('/') and
         '\\' not in href, ('Local URL',p,href))
    path=unquote(parts.path)
    dest = (p.parent/path).resolve() if path else p
    need(dest.is_relative_to(R) and '.git' not in dest.parts and dest.exists(), (p.name,href))
    if not parts.fragment:
        return 'relative_file'
    frag = unquote(parts.fragment)
    if nav is not None and dest == p:
        ident, _, anchor = frag.partition('~')
        need(ident in nav and (not anchor or anchor in nav[ident].ids), (p.name,frag))
        return 'record_link'
    if dest.suffix == '.html':
        page = full if dest == p and full else Markup(read(dest))
        need(frag in page.ids, (p.name,frag))
    elif dest.suffix == '.md':
        headings = re.findall(r'^#{1,6}\s+(.+)$', read(dest), re.M)
        def slug(t):
            return ''.join('-' if c==' ' else c for c in t.strip().lower()
                           if c in '-_ ' or unicodedata.category(c)[0] in 'LN')
        need(frag in {slug(t) for t in headings}, (p.name,frag))
    elif dest.suffix == '.pdf':
        need(re.fullmatch(r'page=\d+',frag) and 1<=int(frag[5:])<=32,frag)
    else:
        need(re.fullmatch(r'L\d+(-L\d+)?', frag),frag)
        need(int(frag.split('L')[-1])<=len(read(dest).splitlines()),('line',frag))
    return 'anchor'


def inspect_web():
    counts, all_urls = {}, set()
    pages = sorted(R.rglob('*.html'))
    need(len(pages) == 6, 'Six HTML documents expected')
    for p in pages:
        text = read(p)
        need(not re.search(r'(?i)\burl\s*\(|@import\s|XMLHttpRequest|navigator\.sendBeacon|WebSocket\(|\bfetch\s*\(',text),p.name)
        full = Markup(text)
        need(full.scripts == int(p.name in ('TP01-reader.html','TP01-lab.html')), p.name)
        nav = None
        if p.name == 'TP01-reader.html':
            nav = {k:Markup(v,True) for k,v in embedded(p.parent.parent).items()}
        c = Counter()
        for item in [full] + list((nav or {}).values()):
            for h in item.links:
                if urlsplit(h).scheme:
                    external(h)
                    all_urls.add(h)
                    c['https'] += 1
                else:
                    c[resolve_local(p,h,nav,full)] += 1
        counts[str(p.relative_to(R))] = {'sha256':digest(p),'links':dict(c),'reader_rows':len(nav or {})}
    return {'html':counts, 'distinct_external_destinations':len(all_urls)}


def markdown():
    # The Markdown corpus uses inline Markdown links. Inspect local destinations
    # and fragment labels as well as the rendered reader links inspected above.
    counts = Counter()
    for p in sorted(R.rglob('*.md')):
        if '.git' in p.parts:
            continue
        text = read(p)
        for h in re.findall(r'\]\(((?:[^\s()]+(?:\([^\s()]*\))?)+)\)',text):
            if urlsplit(h).scheme:
                external(h)
                counts['https'] += 1
            else:
                counts[resolve_local(p,h)] += 1
    return dict(counts)


def inspect_pdf(path, layout):
    import fitz
    spec = json.loads(layout.read_bytes())
    with fitz.open(path) as pdf:
        need(pdf.is_pdf and not pdf.is_encrypted and not pdf.needs_pass and not pdf.is_form_pdf,path.name)
        need(not pdf.embfile_count() and not pdf.get_xml_metadata(), 'Unexpected attachment or metadata')
        meta = pdf.metadata
        need(not meta.get('author') and meta['creator'] in ('TP01 research archive','技术哲学研究档案 TP01'),
             ('PDF credits',meta))
        need(len(pdf)==len(pdf.get_toc())==spec['pages']==32,'Bookmarks')
        need([r[2] for r in pdf.get_toc()] == list(range(1,33)), 'Bookmark order')
        for i in range(1,pdf.xref_length()):
            obj = pdf.xref_object(i)
            need(not re.search(r'/(?:JS|JavaScript|OpenAction|Launch|GoToR|SubmitForm|RichMedia|EmbeddedFile|XFA)\b',obj),
                 (path.name,'PDF active object',i))
        links, names, pages = [], set(), []
        for i, page in enumerate(pdf):
            text = page.get_text()
            need(len(text)>55 and '\ufffd' not in text, ('PDF extraction',i+1))
            need(all(g[1] != 0 for run in page.get_texttrace() for g in run['chars']), ('Missing glyph',i+1))
            for font in page.get_fonts():
                names.add(font[3].split('+')[-1])
            target = set()
            for link in page.get_links():
                kind = link['kind']
                if kind == fitz.LINK_URI:
                    dest = link['uri']
                    external(dest)
                else:
                    dest = link.get('page')
                    need(kind in (fitz.LINK_GOTO,fitz.LINK_NAMED) and isinstance(dest,int) and 0<=dest<len(pdf), (i,link))
                target.add((kind,dest))
                links.append([i+1,kind,dest])
            pages.append(target)
        need(links==spec['links'], ('PDF links', path))
        need(len(spec['measurements'])==32 and all(m['gap']>=9 and not m['over'] and m['bottom']>=24
             for m in spec['measurements']), 'Page geometry')
        need(all(over<=1 for _,over in spec['screens']), 'Mobile report')
        return {'sha256':digest(path),'pages':len(pages),'metadata':meta, 'external_and_internal_rectangles':len(links),
                'bookmarks':len(pdf.get_toc()), 'font_names':sorted(names)},pages


def compare_render(path):
    """Compare a second rendering in the reference environment with the release."""
    import fitz
    reference=R/'paper/TP01-en.pdf'
    need(not reference.samefile(path),'Supply a separately rendered PDF')
    inspect_pdf(path,R/'audit/report-layout.json')
    with fitz.open(reference) as a, fitz.open(path) as b:
        def fields(doc):
            return {k:v for k,v in doc.metadata.items() if k not in ('creationDate','modDate')}
        need(fields(a)==fields(b) and a.get_toc()==b.get_toc(),'PDF fields or bookmark labels')
        need(len(a)==len(b)==32,'Page count')
        for x,y in zip(a,b):
            need(x.rect==y.rect and x.get_text()==y.get_text() and x.get_links()==y.get_links(),
                 ('Page text, shape or links',x.number+1))
            need(x.get_pixmap(dpi=180,alpha=False).samples==y.get_pixmap(dpi=180,alpha=False).samples,
                 ('Rendered pixels',x.number+1))
    print('PASS. 32 corresponding pages at 180 dpi. PDF creation and modification times excluded.')


def check(write=False,with_pdf=True):
    metrics=inspect_web()
    path=R/'audit/documents.json'
    if with_pdf:
        en, ep = inspect_pdf(R/'paper/TP01-en.pdf',R/'audit/report-layout.json')
        zh, zp = inspect_pdf(Z/'report/TP01.pdf',Z/'evidence/report-layout.json')
        need(ep == zp, 'PDF destinations do not correspond page by page')
        metrics['pdf'] = {'English':en,'Chinese':zh,'same_destination_sets_on_each_page':True}
    if write:
        need(with_pdf, 'Regenerate the full document audit')
        path.write_text(json.dumps(metrics,ensure_ascii=False,indent=2)+'\n', encoding='utf-8')
    expected=json.loads(path.read_bytes())
    if not with_pdf:
        expected.pop('pdf')
    need(metrics==expected, 'Document metrics changed')
    print('PASS. Six HTML documents, including all reader records.' +
          (' Two PDF metadata records, glyphs and links checked.' if with_pdf else ''))


if __name__=='__main__':
    opts=argparse.ArgumentParser(description=__doc__)
    opts.add_argument('--write',action='store_true')
    opts.add_argument('--html-only',action='store_true')
    opts.add_argument('--markdown',action='store_true')
    opts.add_argument('--compare-pdf',type=Path,help='Compare a fresh English rendering at 180 dpi')
    args=opts.parse_args()
    need(not (args.compare_pdf and args.html_only),'Remove --html-only when checking a PDF')
    check(args.write,not args.html_only)
    if args.compare_pdf:
        compare_render(args.compare_pdf)
    if args.markdown:
        print('Markdown inline links', markdown())
