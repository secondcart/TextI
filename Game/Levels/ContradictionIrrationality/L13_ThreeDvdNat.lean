import Game.Doc.ContradictionIrrationality


/--
**Leanでの定理名：** `Nat.mod_eq_zero_of_dvd`

### 数学的な意味

`Nat.mod_eq_zero_of_dvd h` は `h : a ∣ b` から `b % a = 0` を示します。

### 使用例

自然数 a, b と `h : a ∣ b` があるとき、次のように書けます。

```lean
exact Nat.mod_eq_zero_of_dvd h
```

ゴール `b % a = 0` を示します。

変数や仮定の名前は例です。実際のゴールに合わせて読み替えてください。
-/
TheoremDoc Nat.mod_eq_zero_of_dvd as "割り切れるなら余りが0（Nat.mod_eq_zero_of_dvd）"

/--
**Leanでの定理名：** `Nat.dvd_of_mod_eq_zero`

### 数学的な意味

`Nat.dvd_of_mod_eq_zero h` は `h : b % a = 0` から `a ∣ b` を示します。

### 使用例

自然数 a, b と `h : b % a = 0` があるとき、次のように書けます。

```lean
exact Nat.dvd_of_mod_eq_zero h
```

ゴール `a ∣ b` を示します。

変数や仮定の名前は例です。実際のゴールに合わせて読み替えてください。
-/
TheoremDoc Nat.dvd_of_mod_eq_zero as "余りが0なら割り切れる（Nat.dvd_of_mod_eq_zero）"

/--
**Leanでの定理名：** `Nat.pow_mod`

### 数学的な意味

`Nat.pow_mod` は `n ^ k % d` を `(n % d) ^ k % d` に書き換えます。

### 使用例

自然数についてゴールに `n ^ k % d` があるとき、次のように書けます。

```lean
rw [Nat.pow_mod]
```

`(n % d) ^ k % d` に書き換えます。

変数や仮定の名前は例です。実際のゴールに合わせて読み替えてください。
-/
TheoremDoc Nat.pow_mod as "べき乗の余りを元の数の余りで計算する（Nat.pow_mod）"

/--
**Leanでの定理名：** `three_dvd_nat`

### 数学的な意味

自然数の平方が3の倍数なら、元の数も3の倍数です。

### 使用例

自然数 n に対しゴールが `3 ∣ n` のとき、次のように書けます。

```lean
apply three_dvd_nat
```

`3 ∣ n ^ 2` を示します。

変数や仮定の名前は例です。実際のゴールに合わせて読み替えてください。
-/
TheoremDoc three_dvd_nat as "自然数の平方が3の倍数なら元も3の倍数（three_dvd_nat）"

World "ContradictionIrrationality"
Level 12
Title "平方が3の倍数なら元の自然数も3の倍数"

Introduction "
### 整数の場合の商と余り（後の演習に向けて）
自然数だけでなく整数 n でも、正の整数3で割ると n = 3 * (n / 3) + n % 3 となり、余りは0、1、2のいずれかです。Lean の整数除算はこの余りが非負になる商を選びます。たとえば n = -4 なら商は -2、余りは2で、-4 = 3 * (-2) + 2 です。整数 n の場合に `∃ j : ℤ, n = 3 * j ∨ n = 3 * j + 1 ∨ n = 3 * j + 2` を示すには `use n / 3` で商を選び、`omega` で余りの範囲を利用できます。これは後の応用で使います。本問では自然数の余りを調べます。


### 3で割った余りを調べる
`n % 3` は自然数 `n` を3で割った余りです。3で割った余りは0、1、2のいずれかで、余りが0の場合ちょうど3で割り切れます。

平方の余りは、元の数の余りを平方して求められます。たとえば、元の余りが2なら、その平方の余りは `2 ^ 2 % 3 = 1` です。三つの場合を調べ、平方の余りが0になるのはいつか考えましょう。
"

/-- 自然数 `n` の平方が3の倍数なら、`n` も3の倍数であることを示してください。 -/
Statement three_dvd_nat (n : ℕ) (h : 3 ∣ n ^ 2) : 3 ∣ n := by
  Hint (strict := true) "`Nat.mod_eq_zero_of_dvd` は整除から余り0を導く定理です。`have hzero : {n} ^ 2 % 3 = 0 := by apply Nat.mod_eq_zero_of_dvd; exact {h}` と書きましょう。"
  have hzero : n ^ 2 % 3 = 0 := by apply Nat.mod_eq_zero_of_dvd; exact h
  Hint (strict := true) "`omega` は、自然数を3で割った余りが0、1、2のどれかであることを示せます。`have hcases : {n} % 3 = 0 ∨ {n} % 3 = 1 ∨ {n} % 3 = 2 := by omega` と書きましょう。"
  have hcases : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  Hint "`rcases {hcases} with h0 | h1 | h2` で、もとの余りを三つの場合に分けましょう。"
  rcases hcases with h0 | h1 | h2
  Hint "余りが0なので3で割り切れます。`apply Nat.dvd_of_mod_eq_zero`、`exact {h0}` で示しましょう。"
  apply Nat.dvd_of_mod_eq_zero
  exact h0
  Hint (strict := true) "余りが1の場合、平方の余りは1です。`have hrem : {n} ^ 2 % 3 = 1 := by rw [Nat.pow_mod, {h1}]` と書きましょう。"
  have hrem : n ^ 2 % 3 = 1 := by rw [Nat.pow_mod, h1]
  Hint (hidden := true) (strict := true) "元の数を3で割った余りが1の場合です。平方の余りと整除の仮定が矛盾しています。新しい等式 `{hrem}` を使い、`omega` でこの場合を閉じましょう。"
  omega
  Hint (strict := true) "余りが2の場合も、`2 ^ 2 % 3` は1です。`have hrem : {n} ^ 2 % 3 = 1 := by rw [Nat.pow_mod, {h2}]` と書きましょう。"
  have hrem : n ^ 2 % 3 = 1 := by rw [Nat.pow_mod, h2]
  Hint (hidden := true) (strict := true) "元の数を3で割った余りが2の場合です。平方の余りと整除の仮定が矛盾しています。新しい等式 `{hrem}` を使い、`omega` でこの場合を閉じましょう。"
  omega

NewTheorem Nat.mod_eq_zero_of_dvd Nat.dvd_of_mod_eq_zero Nat.pow_mod

Conclusion "除法の原理により、自然数を3で割った余りは0、1、2のいずれかです。`Nat.pow_mod` を使うと、`n % 3 = 1` または `2` のとき `n² % 3 = 1` と分かります。平方が3で割り切れるという仮定と矛盾するため、`n % 3 = 0` しか残りません。`omega` は余りの場合分けと矛盾の算術を補助します。"
