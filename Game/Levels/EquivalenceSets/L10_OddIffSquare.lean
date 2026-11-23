import Game.Doc.EquivalenceSets
import Game.Levels.ContrapositionParity.L02_OddSquare
import Game.Levels.ContrapositionParity.L10_OddOfOddSquare

World "EquivalenceSets"
Level 10
Title "整数とその2乗の奇数性は同値"

Introduction "
`IsOdd n ↔ IsOdd (n ^ 2)` は、整数 `n` が奇数であることと、`n` の2乗が奇数であることが同じ条件だという主張です。第5回に証明した結果を見直し、同値の二つの向きにどう当てはめられるか考えましょう。
"

/-- 整数が奇数であることと、その2乗が奇数であることが同値だと示してください。 -/
Statement (n : ℤ) : IsOdd n ↔ IsOdd (n ^ 2) := by
  Hint (hidden := true) "同値を二つの含意に分け、それぞれの結論と仮定が、第5回のどの定理に合うか探しましょう。"
  constructor
  · exact odd_square_custom n
  · exact odd_of_odd_square_custom n

Conclusion "整数からその平方へ進む結果と、平方から元の整数へ戻る結果を合わせて、二つの条件が同値であることを示しました。"
