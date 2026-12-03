import Game.Doc.ContradictionIrrationality
import Game.Mathlib.Irrational
import Mathlib.Tactic.FieldSimp


/--
**Leanでの定義名：** `Real.sqrt`

### 数学的な意味

`Real.sqrt x` は `x ≥ 0` のとき、2乗すると `x` になる非負の実数です。通常の実数の平方根は非負の入力で扱います。Lean では負の入力にも値を定め、`Real.sqrt x = 0` とします。

### 式の書き方（タクティクではありません）

実数 x の平方根を式に書くとき、次のように書けます。

```lean
Real.sqrt x
```

実数を表す式です。例えば非負性のゴールには `exact Real.sqrt_nonneg x` が使えます（定理解放後）。

変数や仮定の名前は例です。実際のゴールに合わせて読み替えてください。
-/
DefinitionDoc Real.sqrt as "実数の平方根（Real.sqrt）"

/--
**Leanでの定理名：** `Real.sq_sqrt`

### 数学的な意味

`Real.sq_sqrt h` は、`h : 0 ≤ x` を使って `(Real.sqrt x) ^ 2 = x` を示します。

### 使用例

実数 x と `h : 0 ≤ x` があるとき、次のように書けます。

```lean
exact Real.sq_sqrt h
```

ゴール `(Real.sqrt x) ^ 2 = x` を示します。

変数や仮定の名前は例です。実際のゴールに合わせて読み替えてください。
-/
TheoremDoc Real.sq_sqrt as "非負の数の平方根を2乗すると元に戻る（Real.sq_sqrt）"

/--
**Leanでの定理名：** `Real.sqrt_pos`

### 数学的な意味

`Real.sqrt_pos` は `0 < Real.sqrt x` と `0 < x` の同値を表します。

### 使用例

実数 x と `h : 0 < x` があるとき、次のように書けます。

```lean
exact Real.sqrt_pos.mpr h
```

ゴール `0 < Real.sqrt x` を示します。逆方向は `.mp` です。

変数や仮定の名前は例です。実際のゴールに合わせて読み替えてください。
-/
TheoremDoc Real.sqrt_pos as "平方根が正になる条件（Real.sqrt_pos）"

/--
**Leanでの定理名：** `Real.sqrt_nonneg`

### 数学的な意味

`Real.sqrt x` は、どの実数 `x` に対しても0以上です。

### 使用例

実数 x に対しゴールが `0 ≤ Real.sqrt x` のとき、次のように書けます。

```lean
exact Real.sqrt_nonneg x
```

平方根の非負性を示します。

変数や仮定の名前は例です。実際のゴールに合わせて読み替えてください。
-/
TheoremDoc Real.sqrt_nonneg as "平方根は非負（Real.sqrt_nonneg）"

/--
**Leanでの定理名：** `div_pow`

### 数学的な意味

`div_pow` は、分数のべき乗 `(a / b) ^ n` を `a ^ n / b ^ n` に書き換えます。

### 使用例

実数 a, b と自然数 n についてゴールに `(a / b) ^ n` があるとき、次のように書けます。

```lean
rw [div_pow]
```

`a ^ n / b ^ n` に書き換えます。

変数や仮定の名前は例です。実際のゴールに合わせて読み替えてください。
-/
TheoremDoc div_pow as "分数のべき乗（div_pow）"

/-- `field_simp [h]` は、分母が0でないという証明 `h` などを使って分母を払います。仮定 `heq` を整理するときは `field_simp [h] at heq` と書きます。 -/
TacticDoc field_simp

/--
**Leanでの定理名：** `nat_square_of_sqrt_eq_div`

### 数学的な意味

自然数 `d, p, q` について、`q ≠ 0` であり、実数の平方根 `Real.sqrt (d : ℝ)` が実数の商 `(p : ℝ) / (q : ℝ)` に等しければ、自然数の等式 `p ^ 2 = d * q ^ 2` が成り立ちます。

### 使用例

自然数 d, p, q と `hq : q ≠ 0`、`h : Real.sqrt (d : ℝ) = (p : ℝ) / (q : ℝ)` があるとき、次のように書けます。

```lean
exact nat_square_of_sqrt_eq_div d p q hq h
```

ゴール `p ^ 2 = d * q ^ 2` を示します。

変数や仮定の名前は例です。実際のゴールに合わせて読み替えてください。
-/
TheoremDoc nat_square_of_sqrt_eq_div as "平方根と分数の等式を自然数に移す（nat_square_of_sqrt_eq_div）"

World "ContradictionIrrationality"
Level 8
Title "平方根を分数と仮定し自然数の等式を得る"

Introduction "
### 平方根を含む実数の等式を整数の計算に移す
自然数 `d` の平方根が、自然数 `p` と `q` を使った分数 `p / q` に等しいとします。分母 `q` は0以外です。実数の等式を2乗し、分母を払えば、自然数だけで書かれた等式 `p ^ 2 = d * q ^ 2` が得られます。`Real.sq_sqrt` では入力が0以上であること、`field_simp` では分母が0でないことをそれぞれ確認します。

`(q : ℝ)` は自然数 `q` を実数として扱うという指定です。割り算はここでは実数の割り算を使い、最後の等式は自然数に戻します。

### どの型で計算しているか
平方根や分数の等式、分母を払う計算は実数 ℝ の等式として扱います。整数・自然数由来の項を含む等式が得られたら、型変換を使い自然数 ℕ の等式に戻します。分母を払うときは分母が0でない根拠も確かめましょう。
"

/-- `√d = p/q` と `q ≠ 0` を使って、自然数の等式 `p ^ 2 = d * q ^ 2` を示してください。 -/
Statement nat_square_of_sqrt_eq_div (d p q : ℕ) (hq : q ≠ 0)
    (h : Real.sqrt (d : ℝ) = (p : ℝ) / (q : ℝ)) : p ^ 2 = d * q ^ 2 := by
  Hint (strict := true) "分母 `{q}` が0でないことを、実数の型で用意します。補助命題は証明と一緒に入力します。`have hqR : ({q} : ℝ) ≠ 0 := by exact_mod_cast {hq}` と書きましょう。完了すると名前の付いた事実を元のゴールで利用できます。"
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  Hint (strict := true) "自然数 `{d}` は0以上なので、`Real.sq_sqrt` が使えます。補助命題は証明と一緒に入力します。`have hsq : (Real.sqrt ({d} : ℝ)) ^ 2 = ({d} : ℝ) := by apply Real.sq_sqrt; positivity` と書きましょう。完了すると名前の付いた事実を元のゴールで利用できます。"
  have hsq : (Real.sqrt (d : ℝ)) ^ 2 = (d : ℝ) := by apply Real.sq_sqrt; positivity
  Hint "`rw [{h}, div_pow] at {hsq}` で、平方根を分数に置き換え、分子と分母それぞれを2乗しましょう。"
  rw [h, div_pow] at hsq
  Hint "`field_simp [{hqR}] at {hsq}` で、分母が0でないことを使って分母を払いましょう。"
  field_simp [hqR] at hsq
  Hint "右辺の掛け算の順番を合わせるため、`rw [mul_comm] at {hsq}` と入力しましょう。"
  rw [mul_comm] at hsq
  Hint "実数の等式を自然数の等式に移します。`exact_mod_cast {hsq}` と入力しましょう。"
  exact_mod_cast hsq

NewTactic field_simp
NewTheorem Real.sq_sqrt Real.sqrt_pos Real.sqrt_nonneg div_pow
NewDefinition Real.sqrt

Conclusion "まず実数で `(√d)² = d` を確認し、`rw [h, div_pow] at hsq` により `(p/q)² = p²/q²` に書き換えました。`field_simp [hqR] at hsq` は `q ≠ 0` を使って分母を払います。最後の `exact_mod_cast hsq` は、実数で得た等式を自然数の等式として使う操作です。どの段階で `ℝ` と `ℕ` を扱っているかを意識しましょう。"
