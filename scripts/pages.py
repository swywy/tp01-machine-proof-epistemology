#!/usr/bin/env python3
"""Regenerate the page concordance from a curated page-to-claim mapping."""
import argparse
from pathlib import Path
import re
import sys
sys.dont_write_bytecode=True
from alignment import R,Z,paper_text,read,table,need

# Each selected query is given by its claim number and its one-based position
# in that claim's queries. Recheck the short names and full output paths below.
PAGES = [
    ('1 5','Scope','GUIDE.md',[]),
    ('1 11','Main argument','argument/answer.md',[]),
    ('2','Positions in the debate','argument/dispute.md',[]),
    ('5 6 7 9','Historical wording','cases/741.md',[]),
    ('4 6','Preprint links','TP01/evidence/corpus.json',[(6,1,'target_theorem_0')]),
    ('7','Isolated check','TP01/evidence/public/FC741UOnly.json',[(7,3,'checkedU')]),
    ('1 3','Use of an answer','method/09-use.md',[(1,1,'uniform_iff')]),
    ('1 2','Objections','argument/dispute.md',[]),
    ('12','Five sets','cases/741-five.md',[(12,1,'five_FC')]),
    ('11 31','Construction','cases/741-exact.md',[(11,2,'X_selfsum'),(11,3,'X_forces_zero')]),
    ('9 10 31','Original set','cases/741-separation.md',[(10,1,'exact_lower'),(10,2,'exact_upper')]),
    ('8 29 30','Source history','cases/741-provenance.md',[(8,1,'equal_objects'),(29,3,'disproof')]),
    ('13','Proof values','TP01/replay/profiles/Records.lean',[(13,1,'checked_equality'),(13,3,'no_N')]),
    ('25 26','Joint choice','method/36-joint.md',[(25,1,'agreement')]),
    ('27 28','Alphabet sizes','method/37-exchange.md',[(27,3,'total'),(28,3,'bound_ten')]),
    ('1 3','Revision policy','method/01-warrant.md',[]),
    ('20 21','Repeated enquiries','method/33-retest.md',[(20,4,'answer_one'),(21,1,'exact_cost')]),
    ('22 23','Disclosure','method/35-disclosure.md',[(23,1,'possible'),(23,3,'unstable')]),
    ('14','Problem 125','cases/125.md',[(14,1,'zeroL'),(14,4,'transfer_125')]),
    ('15','Problem 12','TP01/evidence/public/APN12B.json',[(15,2,'changed12'),(15,3,'from12B')]),
    ('16 17','Parameter choices','method/27-choices.md',[(16,1,'by_text'),(16,2,'by_release')]),
    ('18 19','April failure','TP01/evidence/26-native-diagnostic.txt',[(19,1,'positive_and_zero')]),
    ('24','Proposed study','argument/experiment.md',[]),
    ('1 2 24','Limits and objections','argument/answer.md',[]),
    ('5 6 7 9 31','Specimen entry','cases/741.md',[(31,1,'named_separation')]),
    ('','Queries and controls','VERIFY.md',[]),
    ('2 4','Annotated bibliography','assets/sources.md',[]),
    ('29 31 33 34','Reproduction','REPRODUCE.md',[(31,4,'named_separation')]),
    ('32 33','Import modes','method/38-intervention.md',[(32,2,'direct')]),
    ('34','Order of arguments','method/39-order.md',[(34,4,'no_readout')]),
    ('36','Two examples','method/40-naming.md',[(36,4,'no_slots')]),
    ('35 36','General result','method/40-naming.md',[(35,4,'replacement')]),
]


def main(write=False):
    claims={int(d['id'][-2:]):d for d in table(R,'claims')}
    headings=re.findall(r'^## (TP01-K\d\d · [a-zA-Z ]+)$',read(R/'assets/claims.md'),re.M)
    anchors={int(k[6:8]):k.lower().replace('·','').replace(' ','-') for k in headings}
    need(set(claims)==set(anchors)==set(range(1,37)),'Claim headings')
    proofs=table(R,'proofs')
    all_used=set()
    pages=paper_text(R/'paper')
    out=['# From the paper to the evidence','',
        'Both manuscripts use the same page numbers. Each title links to the English PDF. The adjoining number links to the Chinese page. If a viewer ignores the page fragment, use the printed number or PDF bookmarks. For the editable text, see [the English sections](paper/text/) and [Chinese sections](TP01/report/text/).','',
        'The middle column links to related entries in the [claim table](assets/claims.md). Search the same identifiers in either offline reader. The final column suggests a starting point and, where useful, selected axiom queries. A declaration name links to its output in a particular file. It supports only the corresponding formal step. The map is an editorial aid. For the grounds, qualifications and other checks, read the complete entry.','',
        '| English title and Chinese page | Claim IDs | Selected material |','|---|---|---|']
    need(len(pages)==len(PAGES)==32,'Manuscript page count')
    count=0
    for n,((ids,tag,path,examples),raw) in enumerate(zip(PAGES,pages),1):
        keys=list(map(int,ids.split()))
        all_used.update(keys)
        line=raw.splitlines()[0].split('|')
        need(int(line[0])==n and (R/path).is_file(),(n,path))
        title=line[2]
        main_link=f'[{n:02} · {title}](paper/TP01-en.pdf#page={n}) · [ZH {n:02}](TP01/report/TP01.pdf#page={n})'
        tags=' · '.join(f'[K{k:02}](assets/claims.md#{anchors[k]})' for k in keys)
        trail=[f'[{tag}]({path})']
        for key,idx,short in examples:
            need(key in keys,(n,key))
            q=claims[key]['queries'][idx-1]
            need(q['declaration'].split('.')[-1]==short,(n,key,q,short))
            hits=[p for p in proofs if p['role']=='target' and all(p[k]==q[k] for k in ('log','declaration'))]
            need(len(hits)==1,(n,q,len(hits)))
            log,number=hits[0]['log'],hits[0]['line']
            need(q['declaration'] in read(Z/log).splitlines()[number-1],(n,log,number))
            if n==20:
                need(Path(path).with_suffix('.txt')==Path('TP01')/log,'Problem 12 reference')
            trail.append(f'[`{short}`](TP01/{log}#L{number})')
            count+=1
        out.append(f"| {main_link} | {tags or 'See totals'} | {' · '.join(trail)} |")
    need(all_used==set(claims),'Every claim ID is represented')
    out.extend(['','The two links for `named_separation` on pp. 25 and 28 lead to the original project and the port respectively. For the corrected reference on p. 20 and other editorial details, see the [change record](CHANGELOG.md).',''])
    value='\n'.join(out)
    path=R/'PAGES.md'
    if write:
        path.write_text(value,encoding='utf-8')
    need(read(path)==value,'Page concordance changed')
    print('PASS. Page concordance. 32 pages, 36 claim IDs and',count,'specific query locations.')


if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--write',action='store_true',help='For a separately reviewed edition only')
    main(cli.parse_args().write)
