import Game.Doc.ContradictionIrrationality
import Game.Mathlib.EquivalenceSets

/-- 集合の等号を示すとき、`ext x` は要素 `x` を一つ取り、`x` が左の集合に入ることと右の集合に入ることが同値だと示すゴールに切り替えます。 -/
TacticDoc ext

/-- `by_cases h : P` は、`h : P` が使える場合と、`h : ¬ P` が使える場合に分けます。元のゴールを両方の場合について示します。 -/
TacticDoc by_cases

/-- `push_cast` は、型を変える記号 `↑` を、足し算や引き算などの内側に移します。例えば有理数の差を実数に変える式を、実数に変えた二つの数の差に書き換えます。 -/
TacticDoc push_cast

/--
**Leanでの定理名：** `mul_left_cancel₀`

### 数学的な意味

`mul_left_cancel₀ ha h` は、`ha : a ≠ 0` と `h : a * y = a * z` から `y = z` を示します。

### 使用例

`ha : a ≠ 0`、`h : a * y = a * z` があり、ゴールが `y = z` のとき、次のように書けます。

```lean
exact mul_left_cancel₀ ha h
```

共通の左因子を消去します。

変数や仮定の名前は例です。実際のゴールに合わせて読み替えてください。
-/
TheoremDoc mul_left_cancel₀ as "0でない左の因子を消す（mul_left_cancel₀）"

/--
**Leanでの定理名：** `mul_eq_zero`

### 数学的な意味

実数の積 `u * v` が0になることは、`u = 0` または `v = 0` であることと同値です。積が0だという証明に `mul_eq_zero.mp` を使うと、この二つの場合を取り出せます。

### 使用例

実数 u, v に対し `h : u * v = 0` があるとき、次のように書けます。

```lean
rcases mul_eq_zero.mp h with hu | hv
```

`hu : u = 0` と `hv : v = 0` の二つの場合に分けます。

変数や仮定の名前は例です。実際のゴールに合わせて読み替えてください。
-/
TheoremDoc mul_eq_zero as "積が0なら少なくとも片方が0（mul_eq_zero）"

/--
`refine` は証明の分かっている部分を渡し、`?_` の部分を新しいゴールとして残します。

例えば `refine ⟨x, hx, ?_⟩` は、存在と一意性の証明で証人とその条件を渡し、一意性を残す書き方です。`⟨...⟩` は組を作る記法であり、`refine` に必須ではありません。

定理を部分的に適用することもできます。発展的な例として、`a ≤ c` がゴールのとき、`refine le_trans (b := t) ?_ ?_` は中間の値 `b` に `t` を指定し、`a ≤ t` と `t ≤ c` を残します。`(b := t)` は定理の引数を名前で指定する記法です（`le_trans` の解放後に使えます）。二つの不等式を `have` で示して `exact le_trans hab hbc` とつなぐ方法でも構いません。
-/
TacticDoc refine

/-- `field_simp [ha]` は、分母が0ではないことを示す `ha` を使って分数のある等式の分母を払い、通常の多項式の計算に帰着させます。 -/
TacticDoc field_simp

/--
**Leanでの定理名：** `exists_rat_of_not_irrational`

### 数学的な意味

無理数ではない実数 `x` は、ある有理数 `q` に対して `x = (q : ℝ)` と表せます。

### 使用例

`h : ¬ Irrational x` があるとき、次のように書けます。

```lean
rcases exists_rat_of_not_irrational h with ⟨q, hq⟩
```

有理数 `q : ℚ` と `hq : x = (q : ℝ)` を得ます。

変数や仮定の名前は例です。実際のゴールに合わせて読み替えてください。
-/
TheoremDoc exists_rat_of_not_irrational as "無理数でない数の有理数表示（exists_rat_of_not_irrational）"
