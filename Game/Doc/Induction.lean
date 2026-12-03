import Game.Doc.EquivalenceSets
import Game.Mathlib.Induction

/-- 自然数 `n` について `induction n` を使うと、主張を `n = 0` の場合と帰納段階に分けます。帰納段階では、主張が `k` で成り立つという仮定のもとで、`k + 1` でも成り立つと示します。 -/
TacticDoc induction

/-- `rename_i k ih` は、Lean が自動で付けた参照できない名前を `k` や `ih` に変えます。帰納段階で自然数と帰納法の仮定に名前を付けるときに使えます。 -/
TacticDoc rename_i

/-- `simp` は、登録されている定理で式や命題を簡約します。例えば、自然数の `n + 0` を `n` にできます。 -/
TacticDoc simp

/-- `simpa using h` は、証明 `h` の型とゴールを簡約して、同じ形になれば `h` を使って証明を終えます。`simpa only [定理] using h` は、指定した定理で簡約します。 -/
TacticDoc simpa

/-- `symm` は、等式のゴールの左辺と右辺を入れ替えます。 -/
TacticDoc symm

/--
**Leanでの定義名：** `Nat.succ`

### 数学的な意味

`Nat.succ k` は、自然数 `k` の一つ次の数です。`k + 1` と同じ値を表します。

### 式の書き方（タクティクではありません）

自然数 k の次の数を式に書くとき、次のように書けます。

```lean
Nat.succ k
```

これは数を表す式です。`k + 1` と定義上等しく、単独のタクティクではありません。

変数や仮定の名前は例です。実際のゴールに合わせて読み替えてください。
-/
DefinitionDoc Nat.succ as "自然数の一つ次の数（Nat.succ）"

/--
**Leanでの定義名：** `Finset.range`

### 数学的な意味

`Finset.range n` は、0以上 `n` 未満の自然数の有限集合です。例えば `Finset.range 3` は `0`、`1`、`2` を含みます。

### 式の書き方（タクティクではありません）

0から2までの自然数の有限集合を表すとき、次のように書けます。

```lean
Finset.range 3
```

`0, 1, 2` を含む有限集合を表す式です。単独のタクティクではありません。

変数や仮定の名前は例です。実際のゴールに合わせて読み替えてください。
-/
DefinitionDoc Finset.range as "0から始まる有限集合（Finset.range）"

/--
**Leanでの定理名：** `congrArg`

### 数学的な意味

`congrArg f h` は、等式 `h : a = b` の両辺に関数 `f` を適用して、`f a = f b` を示します。

### 使用例

実数 a, b と `h : a = b` があり、ゴールが `a ^ 2 = b ^ 2` のとき、次のように書けます。

```lean
exact congrArg (fun t : ℝ => t ^ 2) h
```

等式の両辺を2乗します。

変数や仮定の名前は例です。実際のゴールに合わせて読み替えてください。
-/
TheoremDoc congrArg as "等式の両辺に同じ関数を適用する（congrArg）"

/--
**Leanでの定理名：** `Nat.add_succ`

### 数学的な意味

`Nat.add_succ` は `a + Nat.succ b = Nat.succ (a + b)` を示します。

### 使用例

自然数の式 `a + Nat.succ b` がゴールにあるとき、次のように書けます。

```lean
rw [Nat.add_succ]
```

`Nat.succ (a + b)` に書き換えます。

変数や仮定の名前は例です。実際のゴールに合わせて読み替えてください。
-/
TheoremDoc Nat.add_succ as "足す数を1増やすと和も1増える（Nat.add_succ）"

/--
**Leanでの定理名：** `Finset.sum_range_succ`

### 数学的な意味

`Finset.sum_range_succ` は、`0` から `n` までの有限和を、`0` 以上 `n` 未満の範囲の和と最後の項 `f n` に分けます。

### 使用例

`∑ i ∈ Finset.range (n + 1), f i` がゴールにあるとき（例えば f は自然数値関数）、次のように書けます。

```lean
rw [Finset.sum_range_succ]
```

最後の項 `f n` を分離します。

変数や仮定の名前は例です。実際のゴールに合わせて読み替えてください。
-/
TheoremDoc Finset.sum_range_succ as "有限和の最後の項を分ける（Finset.sum_range_succ）"

/--
**Leanでの定理名：** `Nat.div_eq_of_eq_mul_right`

### 数学的な意味

`Nat.div_eq_of_eq_mul_right` は、自然数 `d` が正で `m = d * k` なら、`m / d = k` を示します。

### 使用例

自然数 m, d, k に対しゴールが `m / d = k` のとき、次のように書けます。

```lean
apply Nat.div_eq_of_eq_mul_right
```

`0 < d` と `m = d * k` を示します。

変数や仮定の名前は例です。実際のゴールに合わせて読み替えてください。
-/
TheoremDoc Nat.div_eq_of_eq_mul_right as "自然数の除算を乗算の等式から示す（Nat.div_eq_of_eq_mul_right）"

/--
**Leanでの定理名：** `mul_add`

### 数学的な意味

`mul_add` は、`a * (b + c) = a * b + a * c` を示す分配法則です。

### 使用例

ゴールに `a * (b + c)` があるとき、次のように書けます。

```lean
rw [mul_add]
```

`a * b + a * c` に展開します。

変数や仮定の名前は例です。実際のゴールに合わせて読み替えてください。
-/
TheoremDoc mul_add as "掛け算を足し算に分配する（mul_add）"

/--
**Leanでの定理名：** `pow_succ`

### 数学的な意味

`pow_succ` は、`a ^ (n + 1) = a ^ n * a` を示します。

### 使用例

ゴールに `a ^ (n + 1)` があるとき、次のように書けます。

```lean
rw [pow_succ]
```

`a ^ n * a` に展開します。

変数や仮定の名前は例です。実際のゴールに合わせて読み替えてください。
-/
TheoremDoc pow_succ as "累乗を一段展開する（pow_succ）"

/--
**Leanでの定理名：** `Nat.strong_induction_on`

### 数学的な意味

`induction n using Nat.strong_induction_on` では、ある `k` の主張を示すとき、`k` より小さいすべての自然数で主張が成り立つと仮定できます。

### 使用例

任意の自然数 n に関する命題を証明するとき、次のように書けます。

```lean
induction n using Nat.strong_induction_on
```

n より小さいすべての自然数についての帰納法の仮定を使えます。

変数や仮定の名前は例です。実際のゴールに合わせて読み替えてください。
-/
TheoremDoc Nat.strong_induction_on as "強い数学的帰納法（Nat.strong_induction_on）"

/--
**Leanでの定理名：** `Nat.le_induction`

### 数学的な意味

`induction n, hn using Nat.le_induction` は、下限の仮定 `hn : m ≤ n` があるとき、`n = m` を基底にして帰納法を使います。

### 使用例

`hn : m ≤ n` があり、n に関する命題を証明するとき、次のように書けます。

```lean
induction n, hn using Nat.le_induction
```

m を基底にし、後続の自然数への帰納段階を示します。

変数や仮定の名前は例です。実際のゴールに合わせて読み替えてください。
-/
TheoremDoc Nat.le_induction as "指定した自然数から帰納法を始める（Nat.le_induction）"

/--
**Leanでの定理名：** `Nat.mul_le_mul_left`

### 数学的な意味

`Nat.mul_le_mul_left k h` は、自然数の不等式 `h : a ≤ b` の両辺に `k` を掛け、`k * a ≤ k * b` を示します。

### 使用例

自然数 k, a, b と `h : a ≤ b` があるとき、次のように書けます。

```lean
exact Nat.mul_le_mul_left k h
```

ゴール `k * a ≤ k * b` を示します。

変数や仮定の名前は例です。実際のゴールに合わせて読み替えてください。
-/
TheoremDoc Nat.mul_le_mul_left as "自然数の不等式の両辺に同じ数を掛ける（Nat.mul_le_mul_left）"
