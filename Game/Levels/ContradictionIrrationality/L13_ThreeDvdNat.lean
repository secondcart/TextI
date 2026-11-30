import Game.Doc.ContradictionIrrationality

-- Flat Proof: allow one-step auxiliary goals in both Statement and Runner.
set_option linter.oldObtain false

/-- `Nat.mod_eq_zero_of_dvd h` は `h : a ∣ b` から `b % a = 0` を示します。 -/
TheoremDoc Nat.mod_eq_zero_of_dvd as "割り切れるなら余りが0"

/-- `Nat.dvd_of_mod_eq_zero h` は `h : b % a = 0` から `a ∣ b` を示します。 -/
TheoremDoc Nat.dvd_of_mod_eq_zero as "余りが0なら割り切れる"

/-- `Nat.pow_mod` は `n ^ k % d` を `(n % d) ^ k % d` に書き換えます。 -/
TheoremDoc Nat.pow_mod as "べき乗の余りを元の数の余りで計算する"

/-- 自然数の平方が3の倍数なら、元の数も3の倍数です。 -/
TheoremDoc three_dvd_nat as "自然数の平方が3の倍数なら元も3の倍数"

World "ContradictionIrrationality"
Level 12
Title "平方が3の倍数なら元の自然数も3の倍数"

Introduction "
### 3で割った余りを調べる
`n % 3` は自然数 `n` を3で割った余りです。3で割った余りは0、1、2のいずれかで、余りが0の場合ちょうど3で割り切れます。

平方の余りは、元の数の余りを平方して求められます。たとえば、元の余りが2なら、その平方の余りは `2 ^ 2 % 3 = 1` です。三つの場合を調べ、平方の余りが0になるのはいつか考えましょう。
"

/-- 自然数 `n` の平方が3の倍数なら、`n` も3の倍数であることを示してください。 -/
Statement three_dvd_nat (n : ℕ) (h : 3 ∣ n ^ 2) : 3 ∣ n := by
  Hint "`Nat.mod_eq_zero_of_dvd` は整除から余り0を導く定理です。`obtain hzero : {n} ^ 2 % 3 = 0` の後で `apply Nat.mod_eq_zero_of_dvd`、`exact {h}` を使いましょう。"
  obtain hzero : n ^ 2 % 3 = 0
  apply Nat.mod_eq_zero_of_dvd
  exact h
  Hint "`omega` は、自然数を3で割った余りが0、1、2のどれかであることを示せます。`obtain hcases : {n} % 3 = 0 ∨ {n} % 3 = 1 ∨ {n} % 3 = 2`、続いて `omega` と書きましょう。"
  obtain hcases : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2
  omega
  Hint "`rcases {hcases} with h0 | h1 | h2` で、もとの余りを三つの場合に分けましょう。"
  rcases hcases with h0 | h1 | h2
  Hint "余りが0なので3で割り切れます。`apply Nat.dvd_of_mod_eq_zero`、`exact {h0}` で示しましょう。"
  apply Nat.dvd_of_mod_eq_zero
  exact h0
  Hint "余りが1の場合、平方の余りは1です。`obtain hrem : {n} ^ 2 % 3 = 1`、続いて `rw [Nat.pow_mod, {h1}]` と書くと、`omega` で `{hzero}` との矛盾を示せます。"
  obtain hrem : n ^ 2 % 3 = 1
  rw [Nat.pow_mod, h1]
  omega
  Hint "余りが2の場合も、`2 ^ 2 % 3` は1です。`obtain hrem : {n} ^ 2 % 3 = 1`、続いて `rw [Nat.pow_mod, {h2}]` を使い、`omega` で矛盾を示しましょう。"
  obtain hrem : n ^ 2 % 3 = 1
  rw [Nat.pow_mod, h2]
  omega

NewTheorem Nat.mod_eq_zero_of_dvd Nat.dvd_of_mod_eq_zero Nat.pow_mod

Conclusion "除法の原理により、自然数を3で割った余りは0、1、2のいずれかです。`Nat.pow_mod` を使うと、`n % 3 = 1` または `2` のとき `n² % 3 = 1` と分かります。平方が3で割り切れるという仮定と矛盾するため、`n % 3 = 0` しか残りません。`omega` は余りの場合分けと矛盾の算術を補助します。"
