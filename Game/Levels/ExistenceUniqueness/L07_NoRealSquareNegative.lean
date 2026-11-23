import Game.Doc.EquivalenceSets

World "ExistenceUniqueness"
Level 7
Title "解が一つもない方程式"

Introduction "
`∃! x, P x` は、「`P` を満たす `x` が存在する」と「条件を満たす値がすべてその `x` と一致する」を組み合わせた主張です。解が一つもないときは、存在するという部分が成り立ちません。

この問題では `x ^ 2 = -1` の実数解がただ一つ存在すると仮定します。取り出した解の平方には、すべての実数に共通するどんな性質があるでしょうか。
"

/-- `x ^ 2 = -1` の実数解がただ一つある、という主張を否定してください。 -/
Statement : ¬ (∃! x : ℝ, x ^ 2 = -1) := by
  Hint (hidden := true) "`∃!` の仮定を受け取って、解の候補と方程式を取り出しましょう。平方が0以上になる事実を方程式と比べてください。"
  intro h
  rcases h with ⟨x, hx, hu⟩
  linarith only [sq_nonneg x, hx]

Conclusion "平方が負になる実数は存在しません。よって、解がただ一つ存在するという主張も偽です。"
