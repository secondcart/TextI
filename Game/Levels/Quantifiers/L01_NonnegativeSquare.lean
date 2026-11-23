import Game.Doc.Quantifiers

World "Quantifiers"
Level 1
Title "どの実数の2乗も0以上"

Introduction "
### 「すべての」を読む
`∀ x : ℝ` は「すべての実数 `x` について」と読みます。`ℝ` は実数全体です。`0 ≤ x ^ 2` は「`x` の2乗は0以上」を表し、0に等しい場合も含みます。

`intro x` と書くと、任意の実数を `x` と名づけて使えるようになります。その `x` について結論を示しましょう。

実数を自分自身に掛けると、もとの数が正でも負でも結果は0以上です。0の2乗は0です。`sq_nonneg` はこの性質を表す定理です。
"

/-- どの実数 `x` についても、`x` の2乗が0以上であることを示してください。 -/
Statement : ∀ x : ℝ, 0 ≤ x ^ 2 := by
  intro x
  Hint "`sq_nonneg {x}` で `0 ≤ {x} ^ 2` の証明を得られます。ゴールと同じ命題なので `exact sq_nonneg {x}` と書きましょう。"
  exact sq_nonneg x

NewTactic positivity
NewTheorem sq_nonneg

Conclusion "任意の実数 `x` について、その2乗が0以上であることを示しました。"
