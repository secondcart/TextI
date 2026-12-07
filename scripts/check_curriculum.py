#!/usr/bin/env python3
"""Static checks and optional model-answer export for developers. No Lean execution."""
from pathlib import Path
import argparse, re, csv, sys

ROOT = Path(__file__).resolve().parents[1]
WORLDS = [('Even', 'even', 6), ('LogicMultiples', 'LogicMultiples', 11), ('Quantifiers', 'Quantifiers', 15), ('ParityInequalitiesSets', 'ParityInequalitiesSets', 13), ('ContrapositionParity', 'ContrapositionParity', 12), ('ContradictionIrrationality', 'ContradictionIrrationality', 14), ('EquivalenceSets', 'EquivalenceSets', 11), ('ExistenceUniqueness', 'ExistenceUniqueness', 10), ('Induction', 'Induction', 12), ('Counterexamples', 'Counterexamples', 15), ('ProofPlanning', 'ProofPlanning', 10), ('ComprehensiveReview', 'ComprehensiveReview', 16)]
# String pattern understands escaped quotes and multiline Lean strings.
STRING = r'"(?:[^"\\]|\\[\s\S])*"'
HINT = re.compile(r'^([ \t]*(?:·[ \t]*)?)Hint(?:[ \t]*\((?:hidden|strict)[ \t]*:=[ \t]*(?:true|false)\))*[ \t]+' + STRING + r'[ \t]*$', re.M)

def one(pattern, text, label):
    matches = re.findall(pattern, text, re.M)
    if len(matches) != 1:
        raise ValueError(f'{label}: expected exactly one match: {pattern}')
    return matches[0]

def solution(text):
    # All registered levels use a top-level Statement ... := by, followed by indented proof.
    m = re.search(r'^Statement\b[\s\S]*? := by[ \t]*\n', text, re.M)
    if not m: raise ValueError('no Statement proof')
    tail = text[m.end():]
    # Mask string literals first, so column-zero text in multiline hints does not end the proof.
    mask = re.sub(STRING, lambda a: ''.join('\n' if c == '\n' else ' ' for c in a[0]), tail)
    stop = re.search(r'^(?:(?:New(?:Hidden)?(?:Tactic|Theorem|Definition)|DisabledTactic|OnlyTactic|Conclusion|TacticDoc|TheoremDoc|DefinitionDoc|Template)\b|/?--)', mask, re.M)
    proof = tail[:stop.start()] if stop else tail
    proof = HINT.sub(lambda a: a[1] if '·' in a[1] else '', proof)
    # GameServer's Branch is author-only: it registers alternative-path hints
    # and restores the original proof state. Exclude its indented body from
    # the exported player proof; check_hints still audits every Hint in it.
    kept = []
    branch_indent = None
    for line in proof.splitlines(keepends=True):
        if not line.strip():
            if branch_indent is None:
                kept.append(line)
            continue
        indent = len(line) - len(line.lstrip(' '))
        if branch_indent is not None:
            if indent > branch_indent:
                continue
            branch_indent = None
        if line.strip() == 'Branch':
            branch_indent = indent
            continue
        kept.append(line)
    proof = ''.join(kept)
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
            assert re.match(rf"^L{n:02d}_", stem), (p, "filename does not match Level", n)
            title=one(r'^Title "([^"]+)"$',s,p)
            for k in ('Introduction','Statement','Conclusion'):
                assert len(re.findall(r'^'+k+r'\b',s,re.M))==1,(p,k)
            sol=solution(s)
            assert sol.strip() and 'Hint ' not in sol, p
            assert not re.search(r'\b(?:sorry|admit)\b', sol), p
            assert 'Conclusion "' not in sol, p
            # The game UI exposes top-level tactic steps. Standard have proofs may
            # contain a short tactic sequence on the same physical line.
            for line in sol.splitlines():
                code = line.split('--', 1)[0].strip()
                if not code or code.startswith(('/-', '-/')):
                    continue
                assert not line.startswith((' ', '\t')), (p, 'indented model tactic', line)
                assert not re.search(r'^·|^(?:calc|case|next|first|all_goals|focus)\b|<;>', code), (p, 'unsupported top-level structure', line)
                assert not (re.match(r'^obtain\b', code) and ':=' not in code), (p, 'obsolete obtain without proof', line)
                if re.match(r'^have\b', code):
                    assert re.match(r'^have\s+\S+\s*:.+ := by\s+\S', code), (p, 'model have must declare its proposition and use := by', line)
                if re.search(r'\bby\b|;', code):
                    assert re.match(r'^have\b.+:= by\s+\S', code), (p, 'only inline have proof may contain by/semicolon', line)
                    assert not re.search(r'·|\b(?:calc|case|next|first|all_goals|focus)\b', code), (p, 'unsupported nested structure', line)
            assert not re.search(r'^set_option linter\.oldObtain false', s, re.M), (p, 'obsolete linter workaround')
            new=[a.strip('«»') for line in re.findall(r'^New(?:Hidden)?Tactic (.+)$',s,re.M) for a in line.split()]
            all_new.extend(new)
            if re.search(r'^\s*exfalso\b',sol,re.M): assert 'exfalso' in all_new,(p,'exfalso not unlocked')
            records.append((folder,n,title,p.relative_to(ROOT),sol))
        print(f'OK {world}: {count} levels')
    assert len(records)==145
    assert set(ROOT.glob('Game/Levels/*/*.lean'))==registered
    print(f'OK {len(records)} registered levels; Statement/Introduction/Conclusion; no explicit sorry/admit in extracted model proofs')
    print('OK model proofs: flat top-level steps; inline have proofs allowed; no obsolete obtain')
    # This curriculum uses rcases instead of obtain; check all authored Lean files, including hints and registrations.
    for p in (ROOT / "Game").rglob("*.lean"):
        assert not re.search(r"\bobtain\b", p.read_text(encoding="utf-8")), (p, "obtain remains in curriculum")
    print("OK obtain absent from authored Game Lean sources (proofs, hints, unlocks, docs)")
    assert not re.search(r'`(?:weak\.)?linter\.oldObtain\b', (ROOT/'lakefile.lean').read_text()), 'obsolete package-level linter workaround'
    print('OK no oldObtain linter workaround in package or levels')
    print('NOT checked: Lean elaboration, theorem whitelist, runtime difficulty restrictions, clear status, UI')
    if args.export:
        args.export.parent.mkdir(parents=True,exist_ok=True)
        with args.export.open('w',encoding='utf-8') as f:
            f.write('# Developer-only model solutions\n\nStatic extraction; not compiled. Check against source if any mismatch.\n')
            for w,n,t,p,sol in records:
                f.write(f'\n## {w}/{n}: {t}\n\n`{p}`\n\n```lean\n{sol}\n```\n')
        print(f'Exported {len(records)} model proofs to {args.export}')
if __name__=='__main__': main()
