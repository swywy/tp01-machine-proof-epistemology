#!/usr/bin/env python3
"""Validate curated TP01 citation data. Rebuild offline BibTeX, CSL and reading list."""
from pathlib import Path
import json,re,argparse,subprocess
root=Path(__file__).resolve().parents[1]
A=root/"assets"
def need(b,d):
    if not b: raise ValueError(d)
def year(r):
    return str(r['issued']['date-parts'][0][0]) if 'issued' in r else ''
def name(a):
    return a.get("literal") or ', '.join(filter(bool,[a.get("family"),a.get("given"),a.get("suffix")]))
def fmt(s):
    for a,b in [("&",r"\&"),("#",r"\#"),("_",r"\_"),("%",r"\%"),("$",r"\$")]:
        s=s.replace(a,b)
    return s
def bib(row):
    t=row['record']
    kind={"article-journal":"article","book":"book","chapter":"incollection","report":"techreport",
          "paper-conference":"inproceedings","thesis":"phdthesis"}.get(t["type"],"misc")
    fields={"author":' and '.join(fmt(name(a)) for a in t['author']),"title":'{'+fmt(t["title"])+'}',"year":year(t)}
    place={"article":"journal","incollection":"booktitle","inproceedings":"booktitle","phdthesis":"school",
           "techreport":"institution","misc":"howpublished"}.get(kind)
    if place:fields[place]=fmt((t.get("publisher") if kind in ["phdthesis","techreport"] else t.get("container-title")) or "")
    if t.get('publisher') and kind in ('book','incollection','inproceedings'):fields['publisher']=fmt(t['publisher'])
    if 'arxiv' in row:fields.update(archivePrefix='arXiv',eprint=row['arxiv'],note='Preprint, arXiv:'+row['arxiv'])
    fields.update(volume=t.get('volume'),number=t.get('issue')or t.get('number'),
                  pages=t.get('page','').replace('-','--'),doi=t.get("DOI"),url=t['URL'])
    return '@'+kind+'{'+row['id']+',\n'+',\n'.join('  '+k+' = {'+v+'}' for k,v in fields.items() if v)+'\n}\n'
def identifier(x):
    return bool(re.fullmatch("[a-z][a-z0-9]*",x))
def build():
    source=[json.loads(t) for t in (A/"sources.jsonl").read_text(encoding="utf-8").splitlines()]
    seen=set()
    for row in source:
        t=row['record']
        i=row['id']
        need(identifier(i) and i==t['id'] and i not in seen,i)
        seen.add(i)
        need(all(row.get(a) for a in ['category','audit','use','locator']),i)
        need(all(name(a) for a in t['author']) and t.get('title') and t['URL'].startswith("https://"),i)
        need(year(t) or 'date_note' in row, i)
        if 'checked_copy' in row:
            c=row['checked_copy']
            need(c['pages']>0 and c['bytes']>500 and re.fullmatch('[a-f0-9]{64}',c['sha256']),i)
        if 'arxiv' in row:need(t["URL"].endswith(row["arxiv"]),i)
    need(len({v['record']['DOI'].lower() for v in source if 'DOI' in v['record']})==sum("DOI" in v["record"] for v in source),"DOI duplicates")
    csl=[x['record'] for x in source]
    corpus='\n'.join(bib(r) for r in source)
    text=["---","id: TP01-SOURCES","type: annotated-bibliography","language: zh-CN","---","", "# 核读范围与书目", "",
          f"共 {len(source)} 项，按出版物或版本分别计。{sum('checked_copy' in r for r in source)} 项有可比对的 PDF 副本散列。它们包括作者稿和扫描合订本。数目不代表独立研究数量，也不表示逐页读完或全部经过同行评审。公用仓库、题库和讨论串另见案例表。", "",
          "机器可读总表为 [sources.jsonl](sources.jsonl)。每行的 record 是一项 CSL 记录。其余字段说明著录与核查范围。优先使用正式卷期年，未有卷期年时使用发表题录日期，预印本依所列版本。个别作者稿页码不同于刊物。以作者稿为依据时回到对应稿本查找。未确认日期的网页不补造年份。","",
          "[BibTeX](TP01.bib)　·　[CSL JSON](TP01.csl.json)　·　[生成与比对脚本](../verification/reindex.py)",""]
    for group in ("数学认识论与技术中介","问题、解释与信念传递","文献、题面与作者报告","证据记录与形式工具","可计算性、选择与复核","实验设计"):
        text+=["## "+group,""]
        for r in sorted((a for a in source if a['category']==group),key=lambda x:(year(x["record"]) or "9999",x["id"])):
            t=r["record"]
            authors=' · '.join(name(a) for a in t['author'])
            place=t.get('container-title') or t.get('publisher') or ''
            vol=t.get("volume")or""
            if t.get('issue'):vol+="("+t['issue']+")"
            if t.get('number'):vol+=" № "+t["number"]
            page=t.get('page','').replace('-','–')
            where='，'.join(k for k in [place,vol.strip(),page] if k)
            d=year(t) or '日期未定'
            if 'arxiv' in r:d+=' · arXiv '+r['arxiv']
            publication=t.get("DOI","")
            dates=[]
            for key,label in [('published-online','线上'),('published-print','纸本')]:
                if r.get(key):dates.append(label+' '+'-'.join(map(str,r[key])))
            ref="**["+r["id"]+"]**　"+authors+"（"+d+"）　["+t['title']+"]("+t['URL']+")"
            other=[]
            if where:other.append(where)
            if publication:other.append("`"+publication+"`")
            if len(dates)>1 and dates[0][3:]!=dates[1][3:]:other.append("／".join(dates))
            if 'supplementary_url' in r:other.append('[核读入口]('+r['supplementary_url']+')')
            if 'checked_copy' in r:
                v=r['checked_copy']
                if v['source']!=t['URL'] and not v.get('source_label'):other.append('[参考副本]('+v['source']+')')
            text+=[ref,""]
            if other:text+=["　·　".join(other),""]
            text += [f"{r['audit']}，{r['locator']}。{r['use']}",""]
    return {"TP01.csl.json":json.dumps(csl,ensure_ascii=False,indent=2)+"\n","TP01.bib":corpus,"sources.md":"\n".join(text)},seen
def run(write,pandoc):
    files,ids=build()
    for rel,body in files.items():
        p=A/rel
        if write:p.write_text(body,encoding="utf-8")
        need(p.read_text(encoding="utf-8")==body,"Derived asset changed: "+rel)
    if pandoc:
        for ext,fmt in [('bib','bibtex'),('csl.json','csljson')]:
            data=subprocess.check_output(['pandoc','-f',fmt,'-t','csljson',str(A/("TP01."+ext))])
            parsed=json.loads(data)
            need(len(parsed)==len(ids) and {x["id"] for x in parsed}==ids,"Parser mismatch for "+ext)
    return len(ids)
if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--write',action='store_true')
    p.add_argument('--pandoc',action='store_true',help='Optional independent BibTeX and CSL parse')
    a=p.parse_args()
    print("PASS",run(a.write,a.pandoc),"citation records")
