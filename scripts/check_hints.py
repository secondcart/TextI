#!/usr/bin/env python3
"""Static hint audit. Does not execute Lean or simulate goal matching."""
import argparse
from collections import Counter
from pathlib import Path
import re
from check_curriculum import ROOT, WORLDS, STRING, HINT, solution


def hint_stats(source):
    m = re.search(r'^Statement\b[\s\S]*? := by[ \t]*\n', source, re.M)
    assert m, 'missing Statement proof'
    tail = source[m.end():]
    mask = re.sub(STRING, lambda a: ''.join('\n' if c == '\n' else ' ' for c in a[0]), tail)
    stop = re.search(r'^(?:(?:New(?:Hidden)?(?:Tactic|Theorem|Definition)|DisabledTactic|OnlyTactic|Conclusion|TacticDoc|TheoremDoc|DefinitionDoc|Template)\b|/?--)', mask, re.M)
    end = m.end() + (stop.start() if stop else len(tail))
    tail = source[m.end():end]
    hints = list(HINT.finditer(tail))
    stats = Counter(hints=len(hints), hidden=sum('hidden := true' in h[0] for h in hints),
                    strict=sum('strict := true' in h[0] for h in hints))
    positions = {str(h.start()): h[0] for h in hints}
    text_counts = Counter(re.search(STRING, h[0])[0] for h in hints)
    pending = []
    for line in HINT.sub(lambda h: '__HINT__'+str(h.start()), tail).splitlines():
        t = line.strip()
        if t.startswith('__HINT__'):
            pending.append(positions[t[8:]])
            continue
        if not t or t.startswith(('--', '/-', '-/')):
            continue
        if t.startswith('have '):
            stats['have'] += 1
            if pending and all('strict := true' in h for h in pending):
                stats['have_strict'] += 1
        pending = []
    stats['repeated_text_entries'] = sum(n-1 for n in text_counts.values() if n>1)
    return stats, (m.end(), end)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--baseline', type=Path, help='original project root (optional)')
    args = ap.parse_args()
    total, old_total = Counter(), Counter()
    changed = 0
    for folder, world, count in WORLDS:
        paths = sorted((ROOT/'Game'/'Levels'/folder).glob('*.lean'))
        assert len(paths) == count
        stats = Counter()
        for p in paths:
            s = p.read_text(encoding='utf-8')
            r, bounds = hint_stats(s)
            assert r['have'] == r['have_strict'], (p, 'have without a strictly scoped hint')
            stats.update(r)
            if r['repeated_text_entries']:
                print(f'REVIEW identical text in distinct intended contexts: {p.relative_to(ROOT)} ({r["repeated_text_entries"]} extra entries)')
            if args.baseline:
                before = (args.baseline/p.relative_to(ROOT)).read_text(encoding='utf-8')
                old, old_bounds = hint_stats(before)
                assert solution(before) == solution(s), (p, 'model proof changed')
                assert before[:old_bounds[0]] == s[:bounds[0]], (p, 'statement/header changed')
                assert before[old_bounds[1]:] == s[bounds[1]:], (p, 'post-proof text changed')
                old_total.update(old)
                changed += before != s
        total.update(stats)
        print(f'OK {world}: {count} levels; {stats["hints"]} hints; {stats["have_strict"]}/{stats["have"]} have steps with strict hints')
    print('TOTAL:', dict(total))
    if args.baseline:
        print('BASELINE:', dict(old_total))
        print(f'OK {sum(count for _, _, count in WORLDS)} statements/model proofs and post-proof sections preserved; {changed} changed level files')
    print('NOT checked: Lean elaboration, goal/context matching, alternate proofs, variable-name rendering, Next hint UI')

if __name__ == '__main__':
    main()
