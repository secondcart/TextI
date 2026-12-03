import Game.Doc.Counterexamples


/--
**Leanでの定理名：** `nonneg_eq_of_sq_eq_custom`

### 数学的な意味

2乗が等しい二つの非負の実数は等しいです。

### 使用例

実数 x, y に対しゴールが `x = y` のとき、次のように書けます。

```lean
apply nonneg_eq_of_sq_eq_custom
```

`0 ≤ x`、`0 ≤ y`、`x ^ 2 = y ^ 2` を示します。

変数や仮定の名前は例です。実際のゴールに合わせて読み替えてください。
-/
TheoremDoc nonneg_eq_of_sq_eq_custom as "2乗が等しい非負の実数は等しい（nonneg_eq_of_sq_eq_custom）"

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
  Hint (strict := true) "補助命題は証明と一緒に入力します。`have hprod : ({x} - {y}) * ({x} + {y}) = 0 := by nlinarith [{hsq}]` と書きましょう。完了すると名前の付いた事実を元のゴールで利用できます。"
  have hprod : (x - y) * (x + y) = 0 := by nlinarith [hsq]
  Hint (strict := true) "`mul_eq_zero.mp` は、積が0であるという等式から、どちらかの因数が0であることを取り出します。補助命題は証明と一緒に入力します。`have hsplit : {x} - {y} = 0 ∨ {x} + {y} = 0 := by apply mul_eq_zero.mp; exact {hprod}` と書きましょう。完了すると名前の付いた事実を元のゴールで利用できます。"
  have hsplit : x - y = 0 ∨ x + y = 0 := by apply mul_eq_zero.mp; exact hprod
  Hint (hidden := true) (strict := true) "仮定や定理から必要な情報を取り出します。例えば `rcases {hsplit} with hdiff | hsum` と入力しましょう。新しく付ける名前は自由です。"
  rcases hsplit with hdiff | hsum
  Hint "差が0なら両者は等しいです。仮定 `{hdiff}` を使って `linarith` で示しましょう。"
  linarith
  Hint "`{hx}` と `{hy}` のもとで、`{hsum}` が成り立つなら両方とも0です。ここも `linarith` で示せます。"
  linarith

Conclusion "2乗の差を積に分け、差が0の場合と、非負の二つの数の和が0の場合を確かめました。この定理は第9問でも使用します。"
