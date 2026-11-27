import Game.Doc.ContradictionIrrationality
import Game.Mathlib.EquivalenceSets

/-- 集合の等号を示すとき、`ext x` は要素 `x` を一つ取り、`x` が左の集合に入ることと右の集合に入ることが同値だと示すゴールに切り替えます。 -/
TacticDoc ext

/-- `by_cases h : P` は、`h : P` が使える場合と、`h : ¬ P` が使える場合に分けます。元のゴールを両方の場合について示します。 -/
TacticDoc by_cases

/-- `push_cast` は、型を変える記号 `↑` を、足し算や引き算などの内側に移します。例えば有理数の差を実数に変える式を、実数に変えた二つの数の差に書き換えます。 -/
TacticDoc push_cast

/-- `mul_left_cancel₀ ha h` は、`ha : a ≠ 0` と `h : a * y = a * z` から `y = z` を示します。 -/
TheoremDoc mul_left_cancel₀ as "0でない左の因子を消す"

/-- 実数の積 `u * v` が0になることは、`u = 0` または `v = 0` であることと同値です。積が0だという証明に `mul_eq_zero.mp` を使うと、この二つの場合を取り出せます。 -/
TheoremDoc mul_eq_zero as "積が0なら少なくとも片方が0"

/-- `refine ⟨x, hx, ?_⟩` は、存在と一意性のゴールなどで、既に分かっている部分を渡し、`?_` の箇所だけを新しいゴールとして残します。 -/
TacticDoc refine

/-- `field_simp [ha]` は、分母が0ではないことを示す `ha` を使って分数のある等式の分母を払い、通常の多項式の計算に帰着させます。 -/
TacticDoc field_simp

/-- `exists_rat_of_not_irrational` は、無理数ではない実数 `t` が、ある有理数 `q` に対して `t = (q : ℝ)` と表せることを保証します。 -/
TheoremDoc exists_rat_of_not_irrational as "無理数でない数の有理数表示"
