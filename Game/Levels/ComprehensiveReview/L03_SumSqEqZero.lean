import Game.Doc.ProofPlanning


/--
**Leanでの定理名：** `sum_sq_eq_zero`

### 数学的な意味

二つの実数の平方の和が0なら、元の実数もそれぞれ0です。

### 使用例

実数 x, y と `h : x ^ 2 + y ^ 2 = 0` があるとき、次のように書けます。

```lean
rcases sum_sq_eq_zero x y h with ⟨hx, hy⟩
```

`hx : x = 0` と `hy : y = 0` を得ます。

変数や仮定の名前は例です。実際のゴールに合わせて読み替えてください。
-/
TheoremDoc sum_sq_eq_zero as "平方の和が0なら両方の数が0（sum_sq_eq_zero）"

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
  Hint (hidden := true) (strict := true) "非負な二数の和が0なら、一方だけ正になることはありますか。"
  Hint (hidden := true) (strict := true) "二つの非負な数を足して0になるとき、それぞれの数はどうなりますか。平方の非負性を使いましょう。`have hx2 : {x} ^ 2 = 0 := by nlinarith only [{h}, sq_nonneg {x}, sq_nonneg {y}]` と書きましょう。"
  have hx2 : x ^ 2 = 0 := by nlinarith only [h, sq_nonneg x, sq_nonneg y]
  Hint (hidden := true) (strict := true) "もう一方の平方についても同じ議論を適用できますか。"
  Hint (hidden := true) (strict := true) "もう一方の平方も同じ理由で0になります。`nlinarith only` に和の等式と二つの平方の非負性を渡せます。`have hy2 : {y} ^ 2 = 0 := by nlinarith only [{h}, sq_nonneg {x}, sq_nonneg {y}]` と書きましょう。"
  have hy2 : y ^ 2 = 0 := by nlinarith only [h, sq_nonneg x, sq_nonneg y]
  Hint (hidden := true) (strict := true) "結論は連言です。二つの等式を別々に示しましょう。"
  constructor
  Hint (hidden := true) (strict := true) "`rw [pow_two] at {hx2}` で積が0という等式に直します。`mul_eq_zero.mp` から二つの場合を取り出しましょう。"
  rw [pow_two] at hx2
  rcases mul_eq_zero.mp hx2 with hx | hx
  exact hx
  exact hx
  Hint (hidden := true) (strict := true) "もう一方も同じ方針です。紙の証明で『同様に』と省略される部分を自分で書いてみましょう。"
  rw [pow_two] at hy2
  rcases mul_eq_zero.mp hy2 with hy | hy
  exact hy
  exact hy

Conclusion "
平方が非負であることから各平方が0となり、積が0なら少なくとも片方の因子が0という性質から元の数も0になります。紙の証明で「同様に」と省略できる箇所をLeanで再現しました。`nlinarith` は平方の等式を導く計算に使いましたが、証明の方針は平方の非負性です。
"
