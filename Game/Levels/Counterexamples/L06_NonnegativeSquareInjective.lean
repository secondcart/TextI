import Game.Doc.Counterexamples

-- Flat Proof: allow one-step auxiliary goals in both Statement and Runner.
set_option linter.oldObtain false

/-- 2乗が等しい二つの非負の実数は等しいです。 -/
TheoremDoc nonneg_eq_of_sq_eq_custom as "2乗が等しい非負の実数は等しい"

World "Counterexamples"
Level 6
Title "非負の実数では2乗が等しければ元の数も等しい"

Introduction "
### 非負という仮定を使う
`0 ≤ x` と `0 ≤ y` は、`x` と `y` が非負であることを表します。0もこの条件を満たします。2乗が等しいときに、この二つの仮定から `x = y` を示しましょう。

2乗の差は `x ^ 2 - y ^ 2 = (x - y) * (x + y)` と因数分解できます。今回はこの積が0なので、`x - y = 0` または `x + y = 0` です。`mul_eq_zero.mp` は、積が0だという等式から、この二つの場合のいずれかが成立することを取り出す記法です。和が0のときは、非負の数の和が0になる条件に注目します。
"

/-- 2乗が等しい二つの非負の実数 `x` と `y` が等しいことを示してください。 -/
Statement nonneg_eq_of_sq_eq_custom (x y : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hsq : x ^ 2 = y ^ 2) : x = y := by
  Hint "積を展開すると、仮定 `hsq` により差が0になります。各タクティクを1行ずつ入力し、ゴールの変化を確認しましょう。

```lean
obtain hprod : (x - y) * (x + y) = 0
nlinarith [hsq]
```"
  obtain hprod : (x - y) * (x + y) = 0
  nlinarith [hsq]
  Hint "`mul_eq_zero.mp` は、積が0であるという等式から、どちらかの因数が0であることを取り出します。`obtain hsplit : x - y = 0 ∨ x + y = 0` の後で `apply mul_eq_zero.mp`、`exact hprod` と書き、次に `rcases hsplit with hdiff | hsum` と場合分けしましょう。"
  obtain hsplit : x - y = 0 ∨ x + y = 0
  apply mul_eq_zero.mp
  exact hprod
  rcases hsplit with hdiff | hsum
  Hint "差が0なら両者は等しいです。仮定 `hdiff` を使って `linarith` で示しましょう。"
  linarith
  Hint "`hx` と `hy` のもとで、`hsum` が成り立つなら両方とも0です。ここも `linarith` で示せます。"
  linarith

Conclusion "2乗の差を積に分け、差が0の場合と、非負の二つの数の和が0の場合を確かめました。この定理は第9問でも使用します。"
