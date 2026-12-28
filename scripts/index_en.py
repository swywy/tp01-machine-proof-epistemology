#!/usr/bin/env python3
"""Regenerate or check the English research catalogue. No network access.

The text of the translations is curated. The original verification code parses
the preserved proof records. All evidence paths in the JSONL use TP01/ as base.
"""
from collections import Counter, defaultdict
import argparse
import json
from pathlib import Path
import re
import subprocess
import sys

R = Path(__file__).resolve().parents[1]
A = R / 'assets'
Z = R / 'TP01'
sys.path.insert(0, str(Z / 'verification'))
from run_checks import digest, require
from reindex import name, year, bib
import catalog


def records(p):
    return [json.loads(s) for s in p.read_text(encoding='utf-8').splitlines()]


def output(path, value, write):
    raw = value.encode('utf-8')
    if write:
        path.write_bytes(raw)
    require(path.read_bytes() == raw, f'Stale generated asset {path.name}')


def assert_translation(table, fields):
    en, zh = (records(b / 'assets' / (table + '.jsonl')) for b in (R, Z))
    require(len(zh) == len(en), table)
    for x, y in zip(en, zh):
        require(x.keys() == y.keys(), x.get('id'))
        for k in x.keys() - fields:
            if k == 'checked_copy':
                for m in ('source', 'bytes', 'sha256', 'pages'):
                    require(x[k][m] == y[k][m], x['id'])
            else:
                require(x[k] == y[k], (x['id'], k))
        require(not re.search('[\u3400-\u9fff]', str(x)), x['id'])
    return en


def catalogue(write, parse):
    src = assert_translation('sources', {'category', 'audit', 'locator', 'use', 'catalogue', 'date_note'})
    require(len({x['id'] for x in src}) == 95, 'Source count')
    csl = json.dumps([s['record'] for s in src], ensure_ascii=False, indent=2) + '\n'
    for path, raw, fmt in [('TP01.csl.json', csl, 'csljson'), ('TP01.bib', '\n'.join(map(bib, src)), 'bibtex')]:
        output(A / path, raw, write)
        require((Z / 'assets' / path).read_bytes() == raw.encode(), 'Bibliography change')
        if parse:
            rows = json.loads(subprocess.check_output(['pandoc', '-f', fmt, '-t', 'csljson', str(A / path)]))
            require(len(rows) == len(src) and {r['id'] for r in rows} == {r['id'] for r in src}, fmt)
    text = ['''---
id: TP01-SOURCES
type: annotated-bibliography
language: en-GB
---

# Annotated bibliography and scope of consultation

This catalogue counts 95 publications, versions and other records separately.
For 68 it records a digest of a PDF copy, including author manuscripts and
scans of bound volumes. These counts do not establish independent studies,
complete reading of every page or peer review of all entries. See the case
notes for repositories, registries and discussion threads.

The [machine-readable catalogue](sources.jsonl) provides a CSL record in
the `record` field of each line and describes cataloguing and verification
in the remaining fields. We give priority to the journal issue year and use
publication metadata where no issue year is available. For preprints, follow
the version indicated. Author manuscript pagination may differ from the
published text. Use the corresponding manuscript where the locator refers
to it. No year has been invented for undated pages.

[BibTeX](TP01.bib) · [CSL JSON](TP01.csl.json) · [Generation and comparison script](../scripts/index_en.py)

**Version note for Tsoukalas et al.** The page references in this study,
in particular pp. 36–37, are to [arXiv:2605.22763v2](https://arxiv.org/abs/2605.22763v2)
unless v1 is indicated. The [journal article](https://www.science.org/doi/10.1126/science.aej2213)
appeared in *Science* 394(6820), 234–239 (2026), DOI 10.1126/science.aej2213.
The observations about embedded links apply to the preprint versions inspected.
''']
    groups = ('Epistemology of mathematics and technological mediation',
              'Questions, interpretation and transmission of belief',
              'Sources, problem texts and authors’ reports',
              'Evidence records and formal tools', 'Computability, selection and rechecking', 'Experimental design')
    require({s['category'] for s in src} == set(groups), 'Categories')
    require(sum('checked_copy' in s for s in src) == 68, 'Copy fingerprints')
    for group in groups:
        text += ['## ' + group, '']
        for s in sorted([x for x in src if x['category'] == group], key=lambda x:(year(x['record']) or '9999', x['id'])):
            t = s['record']
            authors = ' · '.join(map(name, t['author']))
            y = year(t) or 'date undetermined'
            vol = t.get('volume') or ''
            if t.get('issue'): vol += '(' + t['issue'] + ')'
            if t.get('number'): vol += ' No. ' + str(t['number'])
            where = ', '.join(filter(None, [t.get('container-title') or t.get('publisher'),
                                           vol.strip(), t.get('page','').replace('-', '–')]))
            if 'arxiv' in s: y += ' · arXiv ' + s['arxiv']
            text += [f"**[{s['id']}]** {authors} ({y}). [{t['title']}]({t['URL']})", '']
            more = [where] if where else []
            if t.get('DOI'): more += [f"`{t['DOI']}`"]
            if s.get('published-online') and s.get('published-print') != s.get('published-online'):
                for key, tag in [('published-online', 'Online'), ('published-print', 'Print')]:
                    if s.get(key): more += [tag + ' ' + '-'.join(map(str, s[key]))]
            if s.get('supplementary_url'):
                more += ['[Text consulted](' + s['supplementary_url'] + ')']
            v = s.get('checked_copy')
            if v and v['source'] != t['URL'] and not v.get('source_label'):
                more += ['[Reference copy](' + v['source'] + ')']
            if more: text += [' · '.join(more), '']
            text += [f"{s['audit']} {s['locator'].rstrip('.')}. {s['use']}", '']
    output(A / 'sources.md', '\n'.join(text), write)
    return {s['id'] for s in src}


def note_table():
    import yaml
    notes = []
    for original in records(Z / 'assets' / 'notes.jsonl'):
        path = original['path']
        p = R / ('GUIDE.md' if path == 'README.md' else path)
        text = p.read_text(encoding='utf-8')
        m = yaml.safe_load(text.split('---', 2)[1])
        for field in ('id', 'type', 'depends_on', 'prerequisites', 'related'):
            require(m.get(field) == original.get(field), (path, field))
        require(not re.search('[\u3400-\u9fff]', text), path)
        m.update(path=p.relative_to(R).as_posix(), heading=re.search('^# (.+)$', text, re.M)[1], sha256=digest(p))
        notes.append(m)
    return notes


def build(write, parse):
    sources = catalogue(write, parse)
    notes = note_table()
    index = {n['id']: n['path'] for n in notes}
    require(len(notes) == len(index) == 61, 'Note count')
    output(A / 'notes.jsonl', catalog.emit(notes), write)
    proofs = catalog.axiom_index()
    require(proofs == records(Z / 'assets' / 'proofs.jsonl'), 'Evidence drift')
    require(Counter(p['lean'] for p in proofs if p['role'] == 'target') == {'4.27.0': 2432, '4.33.1': 373}
            and len(proofs) == 2810, 'Query counts')
    output(A / 'proofs.jsonl', catalog.emit(proofs), write)
    lookup = defaultdict(list)
    for p in proofs:
        lookup[p['log'], p['declaration']].append(p)
    cards = assert_translation('claims', {'kind','claim','limit'})
    require(len({c['id'] for c in cards}) == 36, 'Claim count')
    text = ['''---
id: TP01-CLAIMS
type: claim-map
language: en-GB
---

# Claims open to rechecking

Each entry separates grounds from scope. Declaration links point to saved Lean
output with line numbers starting at 1. Axiom reports support only the formal
component. See the corresponding discussions for normative claims, readings of
sources and thought experiments. Look up reference keys in the [bibliography](sources.md).
''']
    for c in cards:
        require(c['notes'] and set(c['sources']) <= sources, c['id'])
        text += [f"## {c['id']} · {c['kind']}", '', c['claim'], '', '**Scope.** ' + c['limit'], '']
        def group(name, items):
            if items: text.extend(['**' + name + '**  ' + ' · '.join(items), ''])
        group('Argument', [f"[{k}](../{index[k]})" for k in c['notes']])
        group('Sources', [f"`{k}`" for k in c['sources']])
        group('Records', [f"[{Path(p).name}](../TP01/{p})" for p in c['evidence']])
        for p in c['evidence']: require((Z / p).is_file(), p)
        for q in c['queries']:
            k, f = q['declaration'], q['log']
            matches = lookup[f, k]
            require(matches, (c['id'], f, k))
            for item in matches:
                require(item['role'] == q.get('role', 'target'), c['id'])
                mode = 'placeholder control' if item['role'] != 'target' else item['lean']
                text += [f"- [`{k}`](../TP01/{f}) · {mode} · {Path(f).stem}, line {item['line']}"]
        if c['queries']: text.append('')
    output(A / 'claims.md', '\n'.join(text), write)
    nav = ['''---
id: TP01-CONTENTS
type: navigation
language: en-GB
---

# Guide to the research archive

[Claims and evidence](claims.md) · [Annotated bibliography](sources.md) · [Interactive experiments](TP01-lab.html) · [Offline reader](TP01-reader.html)

The following 61 documents accompany 36 claims. The verification record covers
2,805 target queries (2,432 for Lean 4.27.0 and 373 for Lean 4.33.1), with
5 placeholder controls listed separately. These include earlier subsets,
matching names in different files and repeated checks. They do not count
distinct theorems or independent bodies of evidence.

Consult [notes.jsonl](notes.jsonl), [claims.jsonl](claims.jsonl) and
[proofs.jsonl](proofs.jsonl) for individual machine-readable records.
Proof and evidence paths in these tables are relative to [TP01](../TP01/).
English note paths are relative to the repository root. See the
[reproduction instructions](../REPRODUCE.md) for use, limitations and searches.
''']
    for folder, heading in [('.', 'Starting points'), ('argument','Philosophical argument and tests'),
                            ('cases', 'Original questions, sources and objects'),
                            ('method', 'Models, propositions and proofs'), ('assets', 'Literature')]:
        nav += ['## ' + heading, '']
        nav += [f"- [{n['id']} · {n['heading']}](../{n['path']})"
                for n in notes if str(Path(n['path']).parent) == folder]
        nav.append('')
    output(A / 'contents.md', '\n'.join(nav), write)


def find(term):
    for stem in ('claims', 'sources', 'notes', 'proofs'):
        for r in records(A / (stem + '.jsonl')):
            if term.casefold() in str(r).casefold():
                if stem == 'claims': print(r['id'], r['claim'], r['limit'])
                elif stem == 'sources': print(r['id'], r['record']['title'])
                elif stem == 'notes': print(r['id'], r['path'], r['heading'])
                else: print(r['role'], r['lean'], 'TP01/' + r['log'] + ':' + str(r['line']), r['declaration'], r['axioms'])


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    act = cli.add_mutually_exclusive_group()
    act.add_argument('--find')
    act.add_argument('--write', action='store_true')
    cli.add_argument('--pandoc', action='store_true')
    opt = cli.parse_args()
    if opt.find:
        find(opt.find)
    else:
        build(opt.write, opt.pandoc)
        print('PASS. 61 documents, 36 claims, 95 source records, 2,805 target queries and 5 placeholder controls.')
