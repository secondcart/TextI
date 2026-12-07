#!/usr/bin/env python3
"""Regression checks for model proof boundaries."""
import unittest
import re
from check_curriculum import solution, ROOT
from check_hints import hint_stats

class ExtractionTests(unittest.TestCase):
    def test_boundary(self):
        for marker in ['-- trailing comment', '/-- trailing doc -/', 'Conclusion "done"', 'NewTactic foo']:
            with self.subTest(marker=marker):
                src = 'Statement : True := by\n  trivial\n' + marker + '\n  not_a_tactic\n'
                self.assertEqual(solution(src), 'trivial')
                self.assertEqual(hint_stats(src)[0]['hints'], 0)
    def test_multiline_hint(self):
        src = 'Statement : True := by\n  Hint "line\n-- not a boundary\nlast"\n  trivial\nConclusion "done"\n'
        self.assertEqual(solution(src), 'trivial')
        self.assertEqual(hint_stats(src)[0]['hints'], 1)
    def test_renumbered_filenames(self):
        for world in ('EquivalenceSets', 'ProofPlanning', 'ComprehensiveReview'):
            for p in (ROOT / 'Game/Levels' / world).glob('*.lean'):
                with self.subTest(file=p.name):
                    level = int(re.search(r'^Level (\d+)$', p.read_text(), re.M)[1])
                    self.assertEqual(int(p.name[1:3]), level)
    def test_quantifiers_seven(self):
        src = (ROOT / 'Game/Levels/Quantifiers/L07_NotAllNonnegative.lean').read_text()
        self.assertEqual(solution(src).splitlines()[-1], 'linarith')
        self.assertNotIn('Lean4Game checks', solution(src))

if __name__ == '__main__': unittest.main()
