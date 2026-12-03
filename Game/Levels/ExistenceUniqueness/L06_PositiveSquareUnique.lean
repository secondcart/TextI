import Game.Doc.EquivalenceSets


World "ExistenceUniqueness"
Level 6
Title "2乗が等しい正の実数は等しい"

Introduction "
### 2乗の差を積にする
`x ^ 2 = a` と `y ^ 2 = a` から、2乗の差 `x ^ 2 - y ^ 2` は0です。この差は `(x - y) * (x + y)` と書けます。実数の積が0なら、少なくとも一方の因子が0です。

`x` と `y` はどちらも正なので、`x + y` も正です。和が0だという場合はこの性質と矛盾します。差が0だという場合からは `x = y` が得られます。
"

/--
**Leanでの定理名：** `positive_square_unique_custom`

### 数学的な意味

正の実数の2乗が等しければ、元の数は等しくなります。

### 使用例

実数 a, x, y と `hx : 0 < x`、`hy : 0 < y`、`hxa : x ^ 2 = a`、`hya : y ^ 2 = a` があるとき、次のように書けます。

```lean
exact positive_square_unique_custom a x y hx hy hxa hya
```

ゴール `x = y` を示します。

変数や仮定の名前は例です。実際のゴールに合わせて読み替えてください。
-/
TheoremDoc positive_square_unique_custom as "正の平方根は一意（positive_square_unique_custom）"

/-- 2乗が同じ値になる二つの正の実数 `x` と `y` が等しいことを示してください。 -/
Statement positive_square_unique_custom (a x y : ℝ)
    (hx : 0 < x)
    (hy : 0 < y)
    (hxa : x ^ 2 = a)
    (hya : y ^ 2 = a) :
    x = y := by
  Hint (strict := true) "`{hx}` と `{hy}` から、二つの正の実数の和も正だと示します。補助命題は証明と一緒に入力します。`have hsum : 0 < {x} + {y} := by linarith` と書きましょう。完了すると名前の付いた事実を元のゴールで利用できます。"
  have hsum : 0 < x + y := by linarith
  Hint (strict := true) "まず積と平方の差の関係だけを計算しましょう。`ring` は両辺の多項式を展開して同じ形に整理します。補助命題は証明と一緒に入力します。`have hid : ({x} - {y}) * ({x} + {y}) = {x} ^ 2 - {y} ^ 2 := by ring` と書きましょう。完了すると名前の付いた事実を元のゴールで利用できます。"
  have hid : (x - y) * (x + y) = x ^ 2 - y ^ 2 := by ring
  Hint (strict := true) "`{hxa}` と `{hya}` の右辺はともに `{a}` です。その差は0になるので、`{hid}` と合わせて積が0だと示しましょう。補助命題は証明と一緒に入力します。`have hprod : ({x} - {y}) * ({x} + {y}) = 0 := by linarith only [{hid}, {hxa}, {hya}]` と書きましょう。完了すると名前の付いた事実を元のゴールで利用できます。"
  have hprod : (x - y) * (x + y) = 0 := by linarith only [hid, hxa, hya]
  Hint (strict := true) "`mul_eq_zero` は「積が0 ↔ 少なくとも一方の因子が0」という同値です。`.mp` はその左から右の向きを使います。まず `apply mul_eq_zero.mp` と `exact {hprod}` で選言を得て、`rcases` で場合分けしましょう。補助命題は証明と一緒に入力します。`have hor : {x} - {y} = 0 ∨ {x} + {y} = 0 := by apply mul_eq_zero.mp; exact {hprod}` と書きましょう。完了すると名前の付いた事実を元のゴールで利用できます。"
  have hor : x - y = 0 ∨ x + y = 0 := by apply mul_eq_zero.mp; exact hprod
  Hint (hidden := true) (strict := true) "仮定や定理から必要な情報を取り出します。例えば `rcases {hor} with hdiff | hzero` と入力しましょう。新しく付ける名前は自由です。"
  rcases hor with hdiff | hzero
  Hint "差が0という仮定 `{hdiff}` から二つの実数は等しくなります。`linarith` で示しましょう。"
  linarith
  Hint "和が0だという仮定 `{hzero}` は、和が正だという `{hsum}` と矛盾します。`linarith` でこの場合も証明できます。"
  linarith

NewTheorem mul_eq_zero

Conclusion "
### 紙に書くとき
> x² = y² より、(x − y)(x + y) = x² − y² = 0 である。x と y が正なので x + y > 0 であり、積が0になるには x − y = 0 が必要である。したがって x = y である。

平方の差を積に直す計算は `ring` で確かめました。`mul_eq_zero.mp` から得た「差が0、または和が0」を `rcases` で分け、和が0の場合は正であることと矛盾すると示しました。

今回は積が0であるという一つの仮定から、場合分けのための命題を `have hor : ... := by apply mul_eq_zero.mp; exact hprod` で取り出しました。
"
