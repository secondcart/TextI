#!/usr/bin/env python3
"""Check authored inventory documentation (static, not Lean elaboration)."""
from pathlib import Path
import re
from collections import Counter

ROOT = Path(__file__).resolve().parents[1]
DOC = re.compile(r'/--(?P<body>(?:(?!-/)[\s\S])*?)-/\s*\n(?P<kind>TheoremDoc|DefinitionDoc) (?P<name>\S+) as "(?P<title>[^"\n]+)"')
DECL = re.compile(r'^(TheoremDoc|DefinitionDoc) (\S+)\b', re.M)


def main():
    counts = Counter()
    names = {'TheoremDoc': set(), 'DefinitionDoc': set()}
    titles = {}
    all_source = []
    for p in sorted((ROOT / 'Game').rglob('*.lean')):
        src = p.read_text(encoding='utf-8')
        all_source.append(src)
        docs = list(DOC.finditer(src))
        # A declaration can have apostrophes/subscripts at its end.
        assert len(docs) == len(DECL.findall(src)), (p, 'undocumented declaration or nonstandard format')
        for m in docs:
            body, kind, name, title = m['body'], m['kind'], m['name'], m['title']
            assert title.endswith(f'（{name}）'), (p, name, 'missing exact identifier in title')
            assert re.search(r'\*\*Leanでの[^\n]+名：\*\* `'+re.escape(name)+r'`', body), (p, name, 'missing identifier in body')
            assert '### 数学的な意味' in body, (p, name)
            assert re.search(r'### (?:使用例|式の書き方[^\n]*)\n', body), (p, name)
            assert re.search(r'```lean\n\S[^\n]*\n```', body), (p, name, 'missing code example')
            assert titles.setdefault((kind, name), title) == title, (p, name, 'inconsistent duplicate titles')
            counts[kind] += 1
            names[kind].add(name)
    joined = '\n'.join(all_source)
    for kind in ('Theorem', 'Definition'):
        unlocked = {n for line in re.findall(r'^New(?:Hidden)?'+kind+r' (.+)$', joined, re.M) for n in line.split()}
        assert unlocked <= names[kind+'Doc'], (kind, 'missing docs', unlocked-names[kind+'Doc'])
    print(f'OK TheoremDoc: {counts["TheoremDoc"]} registrations, {len(names["TheoremDoc"])} unique identifiers')
    print(f'OK DefinitionDoc: {counts["DefinitionDoc"]} registrations, {len(names["DefinitionDoc"])} unique identifiers')
    print('OK identifiers, headings, code fragments, duplicate titles, and explicit NewTheorem/NewDefinition coverage')
    print('NOT checked: Lean elaboration of Markdown examples, runtime availability, UI rendering')


if __name__ == '__main__':
    main()
