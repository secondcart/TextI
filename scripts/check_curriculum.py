#!/usr/bin/env python3
"""Static checks and optional model-answer export for developers. No Lean execution."""
from pathlib import Path
import argparse, re, csv, sys

ROOT = Path(__file__).resolve().parents[1]
WORLDS = [('Even','even',6),('LogicMultiples','LogicMultiples',11),('Quantifiers','Quantifiers',15),('ParityInequalitiesSets','ParityInequalitiesSets',13),('ContrapositionParity','ContrapositionParity',12),('ContradictionIrrationality','ContradictionIrrationality',14),('EquivalenceSets','EquivalenceSets',11),('ExistenceUniqueness','ExistenceUniqueness',9),('Induction','Induction',12),('Counterexamples','Counterexamples',14),('ReadableProofs','ReadableProofs',9),('ProofPlanning','ProofPlanning',11),('ReadingMathematics','ReadingMathematics',7),('ComprehensiveReview','ComprehensiveReview',16)]
# String pattern understands escaped quotes and multiline Lean strings.
STRING = r'"(?:[^"\\]|\\[\s\S])*"'
HINT = re.compile(r'^([ \t]*(?:·[ \t]*)?)Hint(?:[ \t]*\((?:hidden|strict)[ \t]*:=[ \t]*(?:true|false)\))*[ \t]+' + STRING + r'[ \t]*$', re.M)

def one(pattern, text, label):
    matches = re.findall(pattern, text, re.M)
    if len(matches) != 1:
        raise ValueError(f'{label}: expected exactly one match: {pattern}')
    return matches[0]

def solution(text):
    # All 160 levels use a top-level Statement ... := by, followed by indented proof.
    m = re.search(r'^Statement\b[\s\S]*? := by[ \t]*\n', text, re.M)
    if not m: raise ValueError('no Statement proof')
    tail = text[m.end():]
    # Mask string literals first, so column-zero text in multiline hints does not end the proof.
    mask = re.sub(STRING, lambda a: ''.join('\n' if c == '\n' else ' ' for c in a[0]), tail)
    stop = re.search(r'^(?:New(?:Hidden)?(?:Tactic|Theorem|Definition)|DisabledTactic|OnlyTactic|Conclusion|TacticDoc|TheoremDoc|DefinitionDoc|/--|--|Template)\b', mask, re.M)
    proof = tail[:stop.start()] if stop else tail
    proof = HINT.sub(lambda a: a[1] if '·' in a[1] else '', proof)
    # If a Hint follows a branch marker, keep the marker and the following tactic.
    proof = re.sub(r'^( +)·[ \t]*\n\s*\n', r'\1·\n', proof, flags=re.M)
    lines = [line[2:] if line.startswith('  ') else line for line in proof.strip('\n').splitlines()]
    return '\n'.join(line for line in lines if line.strip())

def main():
    ap = argparse.ArgumentParser(); ap.add_argument('--export', type=Path, help='write developer solution Markdown to this path'); args = ap.parse_args()
    records=[]; all_new=[]; registered=set(); docs=[]
    game=(ROOT/'Game.lean').read_text()
    for folder, world, count in WORLDS:
        agg=ROOT/'Game'/'Levels'/(folder+'.lean')
        assert f'import Game.Levels.{folder}' in game, folder
        imports=re.findall(r'^import Game\.Levels\.'+folder+r'\.(\w+)$',agg.read_text(),re.M)
        assert len(imports)==count and len(set(imports))==count, folder
        files=list((agg.parent/folder).glob('*.lean'))
        assert set(imports)=={p.stem for p in files}, f'{folder}: unregistered or missing files'
        for expected, stem in enumerate(imports,1):
            p=agg.parent/folder/(stem+'.lean'); s=p.read_text(); registered.add(p)
            assert one(r'^World "([^"]+)"$',s,p)==world, p
            n=int(one(r'^Level (\d+)$',s,p)); assert n==expected,(p,n,expected)
            title=one(r'^Title "([^"]+)"$',s,p)
            for k in ('Introduction','Statement','Conclusion'):
                assert len(re.findall(r'^'+k+r'\b',s,re.M))==1,(p,k)
            sol=solution(s)
            assert sol.strip() and 'Hint ' not in sol, p
            assert not re.search(r'\b(?:sorry|admit)\b', sol), p
            assert 'Conclusion "' not in sol, p
            # The game UI exposes top-level tactic steps, not nested tactic states.
            # This is a conservative source-level check, not the Lean parser.
            for line in sol.splitlines():
                code = line.split('--', 1)[0].strip()
                if not code or code.startswith(('/-', '-/')):
                    continue
                assert not re.search(r'^·|\bby\b|^(?:calc|case|next|first|all_goals|focus)\b|<;>|;', code), (p, 'non-flat model proof', line)
                assert not (re.match(r'^have\s+\S+\s*:', code) and ':=' not in code), (p, 'use obtain for auxiliary goals', line)
                assert not line.startswith((' ', '\t')), (p, 'indented model tactic', line)
            # The oldObtain linter can prevent a mathematically complete game proof
            # from being marked completed. The Runner reuses the Statement scope.
            if any(re.match(r'^obtain\b', line) and ':=' not in line for line in sol.splitlines()):
                prefix = s.split('\nStatement', 1)[0]
                assert re.search(r'^set_option linter\.oldObtain false[ \t]*$', prefix, re.M), (p, 'missing oldObtain option before Statement')
            new=[a.strip('«»') for line in re.findall(r'^New(?:Hidden)?Tactic (.+)$',s,re.M) for a in line.split()]
            all_new.extend(new)
            if re.search(r'^\s*exfalso\b',sol,re.M): assert 'exfalso' in all_new,(p,'exfalso not unlocked')
            records.append((folder,n,title,p.relative_to(ROOT),sol))
        print(f'OK {world}: {count} levels')
    assert len(records)==160
    assert set(ROOT.glob('Game/Levels/*/*.lean'))==registered
    print(f'OK {len(records)} registered levels; Statement/Introduction/Conclusion; no explicit sorry/admit in extracted model proofs')
    print('OK flat model proofs: no nested by/cdot/calc/case/combinators or indented tactic lines')
    assert not re.search(r'⟨\s*`linter\.oldObtain\s*,', (ROOT/'lakefile.lean').read_text()), 'do not pass a Mathlib-only option globally to non-Mathlib modules'
    assert re.search(r'⟨\s*`weak\.linter\.oldObtain\s*,\s*false\s*⟩', (ROOT/'lakefile.lean').read_text()), 'missing conditional package option'
    print('OK oldObtain: explicit level-scope option and conditional weak package option')
    print('NOT checked: Lean elaboration, theorem whitelist, runtime difficulty restrictions, clear status, UI')
    if args.export:
        args.export.parent.mkdir(parents=True,exist_ok=True)
        with args.export.open('w',encoding='utf-8') as f:
            f.write('# Developer-only model solutions\n\nStatic extraction; not compiled. Check against source if any mismatch.\n')
            for w,n,t,p,sol in records:
                f.write(f'\n## {w}/{n}: {t}\n\n`{p}`\n\n```lean\n{sol}\n```\n')
        print(f'Exported {len(records)} model proofs to {args.export}')
if __name__=='__main__': main()
