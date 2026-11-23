import Game.Doc.EquivalenceSets

World "ExistenceUniqueness"
Level 8
Title "異なる二つの解がある方程式"

Introduction "
前の問題では、候補が一つも得られないことから「解がただ一つある」を否定しました。今回は `x ^ 2 = 1` を満たす候補が複数あることを使います。

一意性の主張によれば、どの解も最初に選んだ一つの値と等しくなります。異なる二つの解を考え、この性質とどう矛盾するか考えましょう。
"

/-- `x ^ 2 = 1` の実数解がただ一つある、という主張を否定してください。 -/
Statement : ¬ (∃! x : ℝ, x ^ 2 = 1) := by
  Hint (hidden := true) "符号が異なる数を平方にしてみましょう。一意性の仮定をそれぞれの解に適用すると、二つの値は同じ値と等しくなります。"
  intro h
  rcases h with ⟨x, hx, hu⟩
  have hp : (1 : ℝ) = x := hu 1 (by norm_num)
  have hm : (-1 : ℝ) = x := hu (-1) (by norm_num)
  linarith only [hp, hm]

Conclusion "1と−1はどちらも解です。一意性の仮定を両方に適用すると 1 = −1 が従い、矛盾します。"
