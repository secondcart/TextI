import Game.Doc.EquivalenceSets

World "ExistenceUniqueness"
Level 5
Title "2乗が等しい正の実数は等しい"

Introduction "
### 2乗の差を積にする
`x ^ 2 = a` と `y ^ 2 = a` から、2乗の差 `x ^ 2 - y ^ 2` は0です。この差は `(x - y) * (x + y)` と書けます。実数の積が0なら、少なくとも一方の因子が0です。

`x` と `y` はどちらも正なので、`x + y` も正です。和が0だという場合はこの性質と矛盾します。差が0だという場合からは `x = y` が得られます。
"

/-- 正の実数の2乗が等しければ、元の数は等しくなります。 -/
TheoremDoc positive_square_unique_custom as "正の平方根は一意"

/-- 2乗が同じ値になる二つの正の実数 `x` と `y` が等しいことを示してください。 -/
Statement positive_square_unique_custom (a x y : ℝ)
    (hx : 0 < x)
    (hy : 0 < y)
    (hxa : x ^ 2 = a)
    (hya : y ^ 2 = a) :
    x = y := by
  Hint "`{hx}` と `{hy}` から、二つの正の実数の和も正だと示します。

```lean
have hsum : 0 < {x} + {y} := by
  linarith
```"
  have hsum : 0 < x + y := by
    linarith
  Hint "まず積と平方の差の関係だけを計算しましょう。`ring` は両辺の多項式を展開して同じ形に整理します。

```lean
have hid : ({x} - {y}) * ({x} + {y}) = {x} ^ 2 - {y} ^ 2 := by ring
```"
  have hid : (x - y) * (x + y) = x ^ 2 - y ^ 2 := by ring
  Hint "`{hxa}` と `{hya}` の右辺はともに `{a}` です。その差は0になるので、`{hid}` と合わせて積が0だと示しましょう。

```lean
have hprod : ({x} - {y}) * ({x} + {y}) = 0 := by
  linarith only [{hid}, {hxa}, {hya}]
```"
  have hprod : (x - y) * (x + y) = 0 := by
    linarith only [hid, hxa, hya]
  Hint "`.mp` は、`↔` の左側から右側を示す向きを選びます。`mul_eq_zero.mp {hprod}` でどちらかの因子が0だと分かるので、`rcases mul_eq_zero.mp {hprod} with hdiff | hzero` で場合を分けましょう。"
  rcases mul_eq_zero.mp hprod with hdiff | hzero
  · Hint "差が0なら二つの実数は等しくなります。`linarith` で示しましょう。"
    linarith
  · Hint "和が0だという仮定は、和が正だという `{hsum}` と矛盾します。`linarith` でこの場合も証明できます。"
    linarith

NewTheorem mul_eq_zero

Conclusion "
### 紙に書くとき
> x² = y² より、(x − y)(x + y) = x² − y² = 0 である。x と y が正なので x + y > 0 であり、積が0になるには x − y = 0 が必要である。したがって x = y である。

平方の差を積に直す計算は `ring` で確かめ、積が0のときの二つの場合は `mul_eq_zero.mp` で確かめました。
"
