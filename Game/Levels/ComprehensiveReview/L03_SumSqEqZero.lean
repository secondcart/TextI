import Game.Doc.ProofPlanning

/-- 二つの実数の平方の和が0なら、元の実数もそれぞれ0です。 -/
TheoremDoc sum_sq_eq_zero as "平方の和が0なら両方の数が0"

World "ComprehensiveReview"
Level 3
Title "平方の和が0なら両方の数が0"

Introduction "
### 結論へつながる事実を見つける
実数 `x` と `y` の平方を足すと0になります。結論の `x = 0 ∧ y = 0` は、`x = 0` と `y = 0` の両方を示すという意味です。

仮定には `x ^ 2` と `y ^ 2` が現れ、結論には `x` と `y` が現れます。まず平方について何を示せば元の数についての結論に近づけるか考え、そのために使えそうな実数の性質を思い出しましょう。
"

/-- 実数 `x` と `y` の平方の和が0なら、両方の数が0であることを示してください。 -/
Statement sum_sq_eq_zero (x y : ℝ) (h : x ^ 2 + y ^ 2 = 0) :
    x = 0 ∧ y = 0 := by
  Hint (hidden := true) "二つの非負な数を足して0になるなら、それぞれが0です。`sq_nonneg` で平方の非負性を使い、`have hx2 : {x} ^ 2 = 0 := by nlinarith only [{h}, sq_nonneg {x}, sq_nonneg {y}]` と書いてみましょう。"
  have hx2 : x ^ 2 = 0 := by nlinarith only [h, sq_nonneg x, sq_nonneg y]
  Hint (hidden := true) "`{y}` の平方も、同じ三つの事実から0だと分かります。`have hy2 : {y} ^ 2 = 0 := by nlinarith only [{h}, sq_nonneg {x}, sq_nonneg {y}]` と書きます。"
  have hy2 : y ^ 2 = 0 := by nlinarith only [h, sq_nonneg x, sq_nonneg y]
  Hint (hidden := true) "ここまでで両方の平方が0だと分かりました。`constructor` で `∧` の両側を別々のゴールにしましょう。"
  constructor
  · Hint (hidden := true) "平方を掛け算の形に直しましょう。`have hxx : {x} * {x} = 0 := by simpa [pow_two] using {hx2}` と書くと、すでにある等式を `pow_two` で書き換えて使えます。"
    have hxx : x * x = 0 := by simpa [pow_two] using hx2
    Hint (hidden := true) "`mul_eq_zero.mp` は、積が0なら少なくとも一方の因子が0だと示します。`rcases mul_eq_zero.mp {hxx} with hx | hx` で、どちらの因子が0かに応じて場合を分けます。"
    rcases mul_eq_zero.mp hxx with hx | hx
    · Hint (hidden := true) "両方の因子が `{x}` なので、どちらの場合も `exact {hx}` で示せます。"
      exact hx
    · exact hx
  · Hint (hidden := true) "`{y}` についても、まず平方を積に直します。`have hyy : {y} * {y} = 0 := by simpa [pow_two] using {hy2}` と書きましょう。"
    have hyy : y * y = 0 := by simpa [pow_two] using hy2
    Hint (hidden := true) "`rcases mul_eq_zero.mp {hyy} with hy | hy` で二つの場合に分けます。それぞれの仮定はゴールそのものです。"
    rcases mul_eq_zero.mp hyy with hy | hy
    · exact hy
    · exact hy

Conclusion "平方が非負であることを使い、各平方が0だと分かってから、元の数も0であることを示しました。"
