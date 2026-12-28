#!/usr/bin/env python3
"""English views of the preserved JSON outputs containing Chinese labels.
This is post-processing only. It never re-runs a mathematical model.
"""
from pathlib import Path
import argparse
import ast
import json
import re

R = Path(__file__).resolve().parents[1]
Z, A = R / 'TP01', R / 'assets'
HAN = re.compile('[\u3400-\u9fff]')
lexicon = json.loads((A / 'labels.json').read_bytes())


def translate(obj):
    if isinstance(obj, list):
        return [translate(x) for x in obj]
    if isinstance(obj, dict):
        result = {translate(k):translate(v) for k,v in obj.items()}
        if len(result) != len(obj):
            raise ValueError('Label collision')
        return result
    if isinstance(obj, str) and HAN.search(obj):
        return lexicon[obj]
    return obj


def main(write=False):
    # The UI and reference generators have English counterparts. For
    # models that still emit Chinese keys, insist on full coverage.
    for p in (Z/'verification').glob('*.py'):
        if p.stem in ('catalog','lab_test','reader_test','reindex'):
            continue
        for x in ast.walk(ast.parse(p.read_text(encoding='utf-8'))):
            if isinstance(x,ast.Constant) and isinstance(x.value,str) and HAN.search(x.value):
                if x.value not in lexicon:
                    raise ValueError(f'Untranslated field in {p.name} at {x.lineno}')
    out = A / 'outputs'
    if write:
        out.mkdir(exist_ok=True)
    files = sorted((Z/'verification').glob('*.json')) + [Z / 'evidence' / 'reader-tested.json']
    index = ['# English labels for numerical results', '',
             'These are views of preserved JSON files. The numerical values, list order and non-Chinese fields are unchanged. '
             'The original scripts still use the original field names and compare with the original files. '
             'The last view describes the **Chinese** reader test. For the English reader see the '
             '[separate result](../../audit/reader-tested.json).', '',
             'See the [bilingual key](../labels.json) and [generator](../../scripts/results_en.py). '
             'Each original path below is relative to `TP01/`.', '',
             '| English view | Original record |', '|---|---|']
    seen = {'README.md'}
    for p in files:
        src = p.read_text(encoding='utf-8')
        if not HAN.search(src):
            continue
        view = json.dumps(translate(json.loads(src)), ensure_ascii=False, indent=2) + '\n'
        if HAN.search(view) or p.name in seen:
            raise ValueError(p.name)
        seen.add(p.name)
        dest = out / p.name
        if write:
            dest.write_text(view, encoding='utf-8')
        if dest.read_bytes() != view.encode('utf-8'):
            raise ValueError('Stale view ' + p.name)
        path = p.relative_to(Z).as_posix()
        index += [f'| [{p.stem}]({p.name}) | [`{path}`](../../TP01/{path}) |']
    dest = out / 'README.md'
    raw = '\n'.join(index) + '\n'
    if write:
        dest.write_text(raw, encoding='utf-8')
    if dest.read_bytes() != raw.encode('utf-8') or seen != {p.name for p in out.iterdir()}:
        raise ValueError('Stale or incomplete result directory')
    print(f'PASS. {len(seen)-1} translated JSON views match their underlying records.')


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--write', action='store_true')
    main(cli.parse_args().write)
