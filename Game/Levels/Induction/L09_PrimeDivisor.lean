import Game.Doc.Induction

set_option tactic.hygienic true

/--
**Leanでの定理名：** `Nat.exists_dvd_of_not_prime2`

### 数学的な意味

2以上の自然数 `n` が素数でなければ、`n` を割り切る `m` が `2 ≤ m < n` の範囲にあります。

### 使用例

自然数 n と `hn : 2 ≤ n`、`hp : ¬ Nat.Prime n` があるとき、次のように書けます。

```lean
rcases Nat.exists_dvd_of_not_prime2 hn hp with ⟨m, hd, hm, hlt⟩
```

自然数 m と `hd : m ∣ n`、`hm : 2 ≤ m`、`hlt : m < n` を得ます。

変数や仮定の名前は例です。実際のゴールに合わせて読み替えてください。
-/
TheoremDoc Nat.exists_dvd_of_not_prime2 as "合成数には2以上で元より小さい約数がある（Nat.exists_dvd_of_not_prime2）"

World "Induction"
Level 9
Title "2以上の自然数には素因数がある"

Introduction "
**素因数**とは、その数を割り切る素数です。たとえば12は3で割り切れ、3は素数なので、3は12の素因数です。

2以上の自然数 `n` について考えます。 `n` 自身が素数なら、`n` は自分自身の素因数です。素数でない場合は2以上で `n` より小さい約数 `m` を選べます。ここで、`m` の素因数が存在すると仮定できれば、その素因数が `n` も割り切ります。

`m` は `n` の一つ手前とは限りません。小さいすべての数に対する仮定を使える強い帰納法が役立ちます。

ここで使う `Nat.exists_dvd_of_not_prime2` は、`2 ≤ k` かつ `k` が素数でないとき、`m ∣ k`、`2 ≤ m`、`m < k` を満たす自然数 `m` の存在を保証します。Theorems タブにもありますが、まずこの数学的な意味を押さえておきましょう。
"

/-- 2以上の自然数は、それを割り切る素数を少なくとも一つもつことを示してください。 -/
Statement : ∀ n : ℕ, 2 ≤ n → ∃ p : ℕ, Nat.Prime p ∧ p ∣ n := by
  Hint "任意の自然数を `intro n` で受け取り、`induction n using Nat.strong_induction_on` と書きましょう。"
  intro n
  induction n using Nat.strong_induction_on
  Hint "`rename_i k ih` で自然数と帰納法の仮定を命名し、`intro hk` で `2 ≤ k` の仮定を受け取りましょう。"
  rename_i k ih
  intro hk
  Hint (strict := true) "`by_cases hp : Nat.Prime {k}` で `{k}` が素数かどうかの場合に分けます。"
  by_cases hp : Nat.Prime k
  Hint "`{k}` 自身が素数なら、探している素因数は `{k}` です。`refine ⟨{k}, {hp}, 1, ?_⟩` とすると、素数 `{k}` を選び、`{k} = {k} * 1` を示すゴールが残ります。"
  refine ⟨k, hp, 1, ?_⟩
  ring
  Hint (strict := true) "`{k}` が素数でない場合、`Nat.exists_dvd_of_not_prime2` で小さい約数の存在を示せます。この定理に必要なのは `{hk} : 2 ≤ {k}` と `{hp} : ¬ Nat.Prime {k}` です。`have hex : ∃ m : ℕ, m ∣ {k} ∧ 2 ≤ m ∧ m < {k} := by apply Nat.exists_dvd_of_not_prime2; exact {hk}; exact {hp}` と入力しましょう。"
  have hex : ∃ m : ℕ, m ∣ k ∧ 2 ≤ m ∧ m < k := by apply Nat.exists_dvd_of_not_prime2; exact hk; exact hp
  Hint "存在を示したので、`rcases {hex} with ⟨m, hmk, hm2, hmlt⟩` で、小さい約数 `m` と三つの性質を取り出しましょう。"
  rcases hex with ⟨m, hmk, hm2, hmlt⟩
  Hint (strict := true) "次は `{m}` に強い帰納法の仮定 `{ih}` を適用します。`apply {ih} {m}` で `{m} < {k}` と `2 ≤ {m}` が残るので、順に `{hmlt}` と `{hm2}` を使います。`have hprime : ∃ p : ℕ, Nat.Prime p ∧ p ∣ {m} := by apply {ih} {m}; exact {hmlt}; exact {hm2}` と入力しましょう。"
  have hprime : ∃ p : ℕ, Nat.Prime p ∧ p ∣ m := by apply ih m; exact hmlt; exact hm2
  Hint "`rcases {hprime} with ⟨p, hpp, hpm⟩` で素因数 `p` を取り出します。"
  rcases hprime with ⟨p, hpp, hpm⟩
  Hint "`m ∣ k` と `p ∣ m` から、それぞれ商を取り出します。`rcases {hmk} with ⟨b, hb⟩`、`rcases hpm with ⟨a, ha⟩` を使いましょう。"
  rcases hmk with ⟨b, hb⟩
  rcases hpm with ⟨a, ha⟩
  Hint "`k = m * {b}` と `m = {p} * {a}` が得られました。これを合わせると `k = {p} * ({a} * {b})` です。`refine ⟨{p}, {hpp}, {a} * {b}, ?_⟩` で証人を指定し、`rw [hb, ha]`、`ring` と進めましょう。"
  refine ⟨p, hpp, a * b, ?_⟩
  rw [hb, ha]
  ring

NewTheorem Nat.exists_dvd_of_not_prime2

Conclusion "
### 紙に書くとき
> n ≥ 2 とし、2以上で n より小さい数には素因数があると仮定する。n が素数なら n 自身が素因数である。そうでなければ、2 ≤ m < n を満たす n の約数 m を取る。帰納法の仮定により m の素因数 p がある。m = pa、n = mb と書けば n = p(ab) なので、p は n の素因数である。

補助定理で小さい約数 `m` を得てから、`have hprime` で **`m` の素因数が存在する**という中間命題を証明しました。その二段階が強い帰納法の核心です。
"
