#!/usr/bin/env python3
"""Check source alignment without interpreting the texts. No third-party imports."""
from collections import Counter
from hashlib import sha256
from html import unescape
from pathlib import Path
import argparse
import json
import re

R = Path(__file__).resolve().parents[1]
Z = R / 'TP01'
# Only text inside \text{...} may be localised in a TeX annotation.
LEXICON = {
    '或': 'or', '且': 'and', '最终 ': 'eventually ', ' 合法': ' admissible',
    ' 被配置选中': ' is selected by the configuration',
    '若高位未满，则 ': 'if no higher digit is maximal, then ',
    ' 满足 ': ' satisfies ', '对每个 ': 'for each ', ' 且 ': ' with ',
    '任意晚仍有 ': 'arbitrarily late ', '对所有实数 c': 'for all real c', '对 ': 'for ',
    '恒成立': 'always holds', ' 尚未返回结果': ' has yet to return',
    ' 最终为假': ' is eventually false', '最终成立': 'eventually', '密度为零': 'has density zero'
}


def need(test, detail):
    if not test:
        raise ValueError(str(detail))


def read(p):
    return p.read_text(encoding='utf-8')


def table(root, file):
    return [json.loads(line) for line in read(root / 'assets' / (file + '.jsonl')).splitlines()]


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def embedded(root):
    doc = read(root / 'assets' / 'TP01-reader.html')
    need(doc.count('const docs=') == 1, 'Reader data marker')
    rows, _ = json.JSONDecoder().raw_decode(doc.split('const docs=', 1)[-1])
    result = {row[0]: row[4] for row in rows}
    need(len(result) == len(rows) == 3002, 'Reader record count')
    return result


def expressions(html):
    # Keep the order of the blocks. Within one block only, the English
    # sentence can place its TeX expressions in a different order.
    pieces = re.split(r'<(?:p|li|td|th|h\d)\b[^>]*>', html)
    for part in pieces:
        tex = [unescape(s) for s in re.findall(r'<annotation encoding="application/x-tex">(.*?)</annotation>', part, re.S)]
        if tex:
            yield tex


def compare_math():
    zh, en = embedded(Z), embedded(R)
    need(zh.keys() == en.keys(), 'Reader IDs')
    terms, details = Counter(), []

    def translated(match):
        txt = match[1]
        if re.search('[\u3400-\u9fff]', txt):
            terms[txt] += 1
            return '\\text{' + LEXICON[txt] + '}'
        return match[0]
    for key, body in zh.items():
        a, b = list(expressions(body)), list(expressions(en[key]))
        need(len(a) == len(b), (key, 'math-bearing blocks', len(a), len(b)))
        changed = 0
        for idx, (one, two) in enumerate(zip(a, b), 1):
            norm = [re.sub(r'\\text\{([^{}]*)\}', translated, x) for x in one]
            need(Counter(norm) == Counter(two), (key, 'TeX', idx, Counter(norm)-Counter(two), Counter(two)-Counter(norm)))
            changed += norm != two
        if a:
            details.append({'id': key, 'blocks': len(a), 'expressions': sum(map(len,a)), 'reordered_blocks': changed})
    need(set(terms) == set(LEXICON), 'Review the text lexicon')
    total = sum(r['expressions'] for r in details)
    need(total == 3291, total)
    return {'expressions': total, 'blocks': sum(r['blocks'] for r in details),
            'translated_text_items': sum(terms.values()), 'by_document': details}


def paper_text(root):
    t = '\n'.join(read(q) for q in sorted((root / 'text').glob('*.txt')))
    return [item for item in re.split(r'^@@ ', t, flags=re.M) if item.strip()]


def compare_paper():
    zh, en = paper_text(Z / 'report'), paper_text(R / 'paper')
    need(len(zh) == len(en) == 32, 'Page count')
    pages = []
    for i, (a, b) in enumerate(zip(zh, en), 1):
        need(a[:3] == b[:3] == f'{i:02}|', (i,'Page number'))
        ca, cb = [re.findall(r'\[\[([^|]+)\|', t) for t in (a,b)]
        need(Counter(ca) == Counter(cb), (i, ca, cb))
        qa, qb = [Counter(unescape(x) for x in re.findall('<code>(.*?)</code>', t)) for t in (a,b)]
        if i == 20:
            old='evidence/public/APN12BUniformOnly.json'
            corrected='evidence/public/APN12B.json'
            need(qa[old]==1 and qb[corrected]==1,'Problem 12 reference correction')
            del qa[old]
            qa[corrected]+=1
            def keys(name):
                return set(json.loads((Z/name).read_bytes())['target_axioms'])
            targets={'TP01.Replay.changed12','TP01.Replay.from12B'}
            need(targets<=keys(corrected) and not targets&keys(old) and
                 'TP01.Replay.conventions12' in keys(old),'Problem 12 declarations')
        if i == 28:
            qa = Counter(x.replace('python3 ', 'python3 -B ') for x in qa.elements())
            qa.update(['replay/native_suite.py'])
        if i in (2,28):
            qa.update(['TP01/'])
        need(qa == qb,(i,qa-qb,qb-qa))
        counts = []
        for pattern in (r'<div class="formula">', r'<table\b', r'<tr\b', r'<svg\b'):
            na, nb = [len(re.findall(pattern, t)) for t in (a,b)]
            need(na == nb,(i,pattern,na,nb))
            counts.append([na,nb])
        def formulae(text):
            for line in re.findall(r'<div class="formula">(.*?)</div>', text, re.S):
                line = unescape(line).replace('且','and').replace('，',',')
                line = line.replace('时,最少各用',',').replace('种','')
                line = line.replace('the minimum on each side is','').replace('For p','p')
                yield re.sub(r'\s','',line).replace('</sup>.p','</sup>p').removesuffix('.')
        need(list(formulae(a)) == list(formulae(b)), ('formula box',i))
        pages.append({'page':i,'citation_and_navigation_keys':cb,'code_spans_en':sum(qb.values()),
                      'formula_boxes_zh_en':counts[0], 'tables_zh_en':counts[1],
                      'table_rows_zh_en':counts[2],'svg_zh_en':counts[3]})
    return pages


def compare_tables():
    counts = {}
    for k, n in (('notes',61),('claims',36),('sources',95),('proofs',2810)):
        a,b = (table(t,k) for t in (Z,R))
        need(len(a) == len(b) == n, k)
        counts[k] = n
        for x,y in zip(a,b):
            if k == 'proofs':
                need(x == y, k)
                continue
            need(x['id'] == y['id'],k)
            if k == 'notes':
                for key in ('type','depends_on','related','prerequisites','revision','opened_utc'):
                    need(x.get(key)==y.get(key), (x['id'],key))
                need(y['path']==('GUIDE.md' if x['path']=='README.md' else x['path']),y['path'])
                need(digest(Z/x['path']) == x['sha256'] and digest(R/y['path']) == y['sha256'],x['id'])
                need(not re.search(r'[\u3400-\u9fff]',read(R/y['path'])), x['id'])
            if k == 'claims':
                for key in ('notes','sources','evidence','queries'):
                    need(x[key]==y[key],(x['id'],key))
            if k == 'sources':
                need(x['record'] == y['record'], x['id'])
                for attr in ('sha256','pages','bytes','source'):
                    need(x.get('checked_copy',{}).get(attr)==y.get('checked_copy',{}).get(attr), (x['id'],attr))
    for file in ('TP01.csl.json','TP01.bib','proofs.jsonl'):
        need(digest(Z/'assets'/file)==digest(R/'assets'/file),file)
    stimuli = [json.loads((d / 'argument/stimuli.json').read_bytes()) for d in (Z,R)]
    x,y = stimuli
    need(x.keys() == y.keys() and y['language'] == 'en-GB', 'Stimulus structure')
    need(x['observed_participants'] == y['observed_participants'] == 0, 'Design only')
    for k in ('status','id','evidence'):
        need(x[k] == y[k], k)
    for group in ('facts','primary','secondary','transfer'):
        need(len(x[group]) == len(y[group]), group)
        for a,b in zip(x[group],y[group]):
            for k in ('id','correct','required_facts'):
                need(a.get(k) == b.get(k), (group,k))
    return counts


def main(write=False):
    stats = {'scope':'Structural alignment only. Natural language and normative inferences require review.',
             'records':compare_tables(), 'mathml':compare_math(), 'manuscript':compare_paper()}
    path = R / 'audit/alignment.json'
    if write:
        path.write_text(json.dumps(stats, indent=2, ensure_ascii=False) + '\n', encoding='utf-8')
    need(json.loads(path.read_bytes()) == stats, 'Stale audit/alignment.json')
    print('PASS. Bilingual record keys, manuscript references and',stats['mathml']['expressions'],
          'TeX annotations in',stats['mathml']['blocks'],'math-bearing blocks.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write',action='store_true')
    main(parser.parse_args().write)
