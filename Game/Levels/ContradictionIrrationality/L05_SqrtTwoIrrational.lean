import Game.Levels.ContradictionIrrationality.L04_CoprimeSquareNe
import Game.Levels.ContradictionIrrationality.L12_SqrtFractionSquare


/--
**Leanでの定義名：** `Irrational`

### 数学的な意味

`Irrational x` は、実数 `x` が有理数として表せないという命題です。

### 式の書き方（タクティクではありません）

実数 x が無理数であるという命題を書くとき、次のように書けます。

```lean
Irrational x
```

命題を表す式です。仮定やゴールに書き、無理数性を証明します。単独のタクティクではありません。

変数や仮定の名前は例です。実際のゴールに合わせて読み替えてください。
-/
DefinitionDoc Irrational as "無理数であること（Irrational）"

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

/--
**Leanでの定理名：** `Irrational.ne_rat`

### 数学的な意味

`Irrational.ne_rat hx r` は、無理数 `x` が有理数 `r` に等しくないことを示します。

### 使用例

実数 x、有理数 r と `hx : Irrational x` があるとき、次のように書けます。

```lean
exact Irrational.ne_rat hx r
```

ゴール `x ≠ (r : ℝ)` を示します。

変数や仮定の名前は例です。実際のゴールに合わせて読み替えてください。
-/
TheoremDoc Irrational.ne_rat as "無理数は有理数と等しくない（Irrational.ne_rat）"

/--
**Leanでの定理名：** `nonnegative_rational_as_coprime_fraction`

### 数学的な意味

非負の有理数は、互いに素な自然数の分子・分母を用いた分数で表せます。分母は0以外です。

### 使用例

実数 x と `hx : 0 ≤ x`、`hr : ¬ Irrational x` があるとき、次のように書けます。

```lean
rcases nonnegative_rational_as_coprime_fraction hx hr with ⟨p, q, hq, hcop, heq⟩
```

自然数 p, q、分母の非零性、互いに素であること、分数表示の等式を得ます。

変数や仮定の名前は例です。実際のゴールに合わせて読み替えてください。
-/
TheoremDoc nonnegative_rational_as_coprime_fraction as "非負の有理数を既約分数で表す（nonnegative_rational_as_coprime_fraction）"

theorem nonnegative_rational_as_coprime_fraction {x : ℝ} (hx : 0 ≤ x) (hr : ¬ Irrational x) :
    ∃ p q : ℕ, q ≠ 0 ∧ Nat.Coprime p q ∧ x = (p : ℝ) / (q : ℝ) := by
  rcases exists_rat_of_not_irrational hr with ⟨r, heq⟩
  have hrR : 0 ≤ (r : ℝ) := by
    rw [← heq]
    exact hx
  have hrQ : 0 ≤ r := by exact_mod_cast hrR
  have hn : (r.num.natAbs : ℤ) = r.num := Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hrQ)
  have hnR : (r.num.natAbs : ℝ) = (r.num : ℝ) := by rw [← Int.cast_natCast, hn]
  exact ⟨r.num.natAbs, r.den, r.den_ne_zero, r.reduced, by rw [heq, hnR, Rat.cast_def]⟩

/--
**Leanでの定理名：** `irrational_sqrt_of_coprime_square_ne`

### 数学的な意味

互いに素な自然数 `p, q` に対し `p ^ 2 = d * q ^ 2` が不可能なら、`√d` は無理数です。

### 使用例

自然数 d に対しゴールが `Irrational (Real.sqrt (d : ℝ))` のとき、次のように書けます。

```lean
apply irrational_sqrt_of_coprime_square_ne
```

`∀ p q : ℕ, Nat.Coprime p q → p ^ 2 ≠ d * q ^ 2` を示します。

変数や仮定の名前は例です。実際のゴールに合わせて読み替えてください。
-/
TheoremDoc irrational_sqrt_of_coprime_square_ne as "既約分数の矛盾から平方根の無理数性を示す（irrational_sqrt_of_coprime_square_ne）"

theorem irrational_sqrt_of_coprime_square_ne (d : ℕ)
    (h : ∀ p q : ℕ, Nat.Coprime p q → p ^ 2 ≠ d * q ^ 2) :
    Irrational (Real.sqrt (d : ℝ)) := by
  by_contra hr
  rcases nonnegative_rational_as_coprime_fraction (Real.sqrt_nonneg _) hr with ⟨p, q, hq, hcop, hx⟩
  exact h p q hcop (nat_square_of_sqrt_eq_div d p q hq hx)

/--
**Leanでの定理名：** `irrational_sqrt_two_custom`

### 数学的な意味

2の平方根は無理数です。既約分数で表せると仮定し、分子と分母の偶奇から矛盾を導きます。

### 使用例

ゴールが `Irrational (Real.sqrt 2)` のとき、次のように書けます。

```lean
exact irrational_sqrt_two_custom
```

ゴールが閉じます。

変数や仮定の名前は例です。実際のゴールに合わせて読み替えてください。
-/
TheoremDoc irrational_sqrt_two_custom as "2の平方根は無理数（irrational_sqrt_two_custom）"

World "ContradictionIrrationality"
Level 9
Title "2の平方根は無理数"

Introduction "
### 既約分数で表せると仮定する
整数を分子と分母にした分数で表せる実数を**有理数**と呼びます。分母は0以外です。有理数として表せない実数が**無理数**です。Lean では `Irrational` で表します。

非負の有理数を約分すると、分子 `p` と分母 `q` を互いに素な自然数として選べます。この表し方を**既約分数**と呼びます。例えば 6/10 は 3/5 と同じ有理数で、3と5は互いに素です。0は0/1と表せます。分子の非負性と分母の非零性は別の条件です。

ここで使うのが、左の Theorems にある `nonnegative_rational_as_coprime_fraction` という定理です。名前は長いですが、意味は「**0以上の有理数は、互いに素な自然数を使った分数で表せる**」です。

この定理を使うには、対象の実数 `x` について、次の2つを示します。
- `0 ≤ x`：`x` は0以上である。
- `¬ Irrational x`：`x` は無理数ではない（有理数である）。

すると、ある自然数 `p, q` が存在し、`q ≠ 0`、`Nat.Coprime p q`、`x = (p : ℝ) / (q : ℝ)` が得られます。今回は `x = Real.sqrt 2` として使います。

`√2` が有理数だと仮定し、第7問の分子・分母の偶奇の結論と、第8問の平方根から自然数の等式への変換を組み合わせましょう。
"

/-- `Real.sqrt 2` が無理数であることを示してください。 -/
Statement irrational_sqrt_two_custom : Irrational (Real.sqrt 2) := by
  Hint "`by_contra h` で、`√2` が無理数でないと仮定しましょう。"
  by_contra h
  Hint (strict := true) "`Real.sqrt_nonneg` を使い、`√2 ≥ 0` を補助命題 `hnonneg` として示します。補助命題は証明と一緒に入力します。`have hnonneg : 0 ≤ Real.sqrt 2 := by apply Real.sqrt_nonneg` と書きましょう。完了すると名前の付いた事実を元のゴールで利用できます。"
  have hnonneg : 0 ≤ Real.sqrt 2 := by apply Real.sqrt_nonneg
  Hint (strict := true) "Introductionで紹介した `nonnegative_rational_as_coprime_fraction` を使います。この定理に必要なのは、`√2` が0以上であること（`{hnonneg}`）と、無理数ではないこと（`{h}`）です。補助命題は証明と一緒に入力します。`have hfrac : ∃ p q : ℕ, q ≠ 0 ∧ Nat.Coprime p q ∧ Real.sqrt 2 = (p : ℝ) / (q : ℝ) := by apply nonnegative_rational_as_coprime_fraction; exact {hnonneg}; exact {h}` と書きましょう。完了すると名前の付いた事実を元のゴールで利用できます。"
  have hfrac : ∃ p q : ℕ, q ≠ 0 ∧ Nat.Coprime p q ∧ Real.sqrt 2 = (p : ℝ) / (q : ℝ) := by apply nonnegative_rational_as_coprime_fraction; exact hnonneg; exact h
  Hint "`rcases {hfrac} with ⟨p, q, hq, hcop, heq⟩` で、分子・分母と3つの条件を取り出します。"
  rcases hfrac with ⟨p, q, hq, hcop, heq⟩
  Hint (strict := true) "第8問の定理で平方根を含む等式を自然数の等式に変えます。補助命題は証明と一緒に入力します。`have hsq : {p} ^ 2 = 2 * {q} ^ 2 := by apply nat_square_of_sqrt_eq_div; exact {hq}; exact {heq}` と書きましょう。完了すると名前の付いた事実を元のゴールで利用できます。"
  have hsq : p ^ 2 = 2 * q ^ 2 := by apply nat_square_of_sqrt_eq_div; exact hq; exact heq
  Hint (strict := true) "第7問は、互いに素な `{p}`、`{q}` がこの等式を満たすことはないと示しました。補助命題は証明と一緒に入力します。`have hbad : {p} ^ 2 ≠ 2 * {q} ^ 2 := by apply coprime_square_ne; exact {hcop}` と書きましょう。完了すると名前の付いた事実を元のゴールで利用できます。"
  have hbad : p ^ 2 ≠ 2 * q ^ 2 := by apply coprime_square_ne; exact hcop
  Hint (hidden := true) (strict := true) "今のゴールを示すために、使える仮定や定理を適用します。`apply {hbad}` と入力しましょう。"
  apply hbad
  exact hsq

NewTheorem nonnegative_rational_as_coprime_fraction exists_rat_of_not_irrational Irrational.ne_rat
NewDefinition Irrational

Conclusion "
### 紙の証明
> `√2` が有理数だと仮定する。`√2 ≥ 0` なので、`√2 = p/q` を満たす互いに素な自然数 `p, q` があり、`q ≠ 0` である。両辺を2乗して分母を払うと `p² = 2q²` となる。第7問により、この等式を満たす `p, q` の両方は偶数となるため、互いに素であることに矛盾する。よって `√2` は無理数である。

`hnonneg` で平方根が非負であると確かめ、`hfrac` で既約分数による表示を準備し、`hsq` で自然数の等式へ進みました。最後に `hbad` と `hsq` が両立しないことを示します。`hfrac` を分解すると、`p : ℕ`、`q : ℕ`、`hq : q ≠ 0`、`hcop : Nat.Coprime p q`、`heq : √2 = p/q` が得られるので、一つずつ用途を確認しましょう.
"
