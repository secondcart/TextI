import Game.Doc.ProofPlanning

World "ComprehensiveReview"
Level 16
Title "連立一次方程式の一般の一意解を示す"

Introduction "
実数 `a` と `b` を右辺に持つ二つの方程式 `x + y = a`、`2 * x - y = b` を考えます。`ℝ × ℝ` は実数二つの組の型で、`p.1` と `p.2` はその成分です。

`∃!` は、条件を満たす組がただ一つ存在するという意味です。二つの式を組み合わせて候補を求め、任意の解がその候補と一致することを示しましょう。
"

/-- 任意の実数 `a`、`b` に対し、二つの方程式をともに満たす実数の組がただ一つあると示してください。 -/
Statement (a b : ℝ) : ∃! p : ℝ × ℝ, p.1 + p.2 = a ∧ 2 * p.1 - p.2 = b := by
  Hint (hidden := true) "二つの等式を足すと第2成分が消えます。第1成分を `a` と `b` で表し、その式を代入して第2成分も表しましょう。"
  refine ⟨((a + b) / 3, (2 * a - b) / 3), ?_, ?_⟩
  · constructor
    · linarith
    · linarith
  · intro p hp
    Hint (hidden := true) "任意の解を成分に分け、二つの式から各成分が候補の値に等しいと示しましょう。"
    rcases p with ⟨x, y⟩
    rcases hp with ⟨h₁, h₂⟩
    have hx : x = (a + b) / 3 := by linarith only [h₁, h₂]
    have hy : y = (2 * a - b) / 3 := by linarith only [h₁, h₂]
    rw [hx, hy]

Conclusion "
紙では、二式を足して 3x = a + b を得ます。その値を一式目に戻すと y = (2a − b)/3 です。この組を代入すると両方を満たし、どの解についても同じ計算で同じ組を得るため、解は一意です。
"
