import Game.Doc.Induction

set_option tactic.hygienic true

/-- 2以上の自然数 `n` が素数でなければ、`n` を割り切る `m` が `2 ≤ m < n` の範囲にあります。 -/
TheoremDoc Nat.exists_dvd_of_not_prime2 as "合成数には2以上で元より小さい約数がある"

World "Induction"
Level 8
Title "2以上の自然数には素因数がある"

Introduction "
**素因数**とは、その数を割り切る素数です。たとえば12は3で割り切れ、3は素数なので、3は12の素因数です。

2以上の自然数 `n` について考えます。 `n` 自身が素数なら、`n` は自分自身の素因数です。素数でない場合は2以上で `n` より小さい約数 `m` を選べます。ここで、`m` の素因数が存在すると仮定できれば、その素因数が `n` も割り切ります。

`m` は `n` の一つ手前とは限りません。小さいすべての数に対する仮定を使える強い帰納法が役立ちます。
"

/-- 2以上の自然数は、それを割り切る素数を少なくとも一つもつことを示してください。 -/
Statement : ∀ n : ℕ, 2 ≤ n → ∃ p : ℕ, Nat.Prime p ∧ p ∣ n := by
  Hint "任意の自然数を `intro n` で受け取り、`induction n using Nat.strong_induction_on` と書きましょう。"
  intro n
  induction n using Nat.strong_induction_on
  Hint "`rename_i k ih` で自然数と帰納法の仮定を命名し、`intro hk` で `2 ≤ k` の仮定を受け取りましょう。"
  rename_i k ih
  intro hk
  Hint "`by_cases hp : Nat.Prime {k}` で `{k}` が素数かどうかの場合に分けます。"
  by_cases hp : Nat.Prime k
  · Hint "`{k}` が素数の場合には、`{k} = {k} * 1` を使えます。`refine ⟨{k}, {hp}, 1, ?_⟩` で素数と商を選び、等式は `ring` で示しましょう。"
    refine ⟨k, hp, 1, ?_⟩
    ring
  · Hint "`obtain ⟨m, hmk, hm2, hmlt⟩ := Nat.exists_dvd_of_not_prime2 {hk} {hp}` で約数を取り出しましょう。"
    obtain ⟨m, hmk, hm2, hmlt⟩ := Nat.exists_dvd_of_not_prime2 hk hp
    Hint "`{m}` は `{k}` より小さく2以上です。 `obtain ⟨p, hpp, hpm⟩ := {ih} {m} {hmlt} {hm2}` で帰納法の仮定を使うと、`{m}` の素因数が得られます。"
    obtain ⟨p, hpp, hpm⟩ := ih m hmlt hm2
    Hint "`{hmk}` と `{hpm}` から商を取り出します。 `rcases {hmk} with ⟨b, hb⟩` と `rcases {hpm} with ⟨a, ha⟩` で、二つの割り切れる条件を等式として使えます。"
    rcases hmk with ⟨b, hb⟩
    rcases hpm with ⟨a, ha⟩
    Hint "`{k} = {m} * {b}` と `{m} = {p} * {a}` から、`{p}` に掛ける整数が分かります。`refine ⟨{p}, {hpp}, {a} * {b}, ?_⟩`、`rw [{hb}, {ha}]`、`ring` の順に書きましょう。"
    refine ⟨p, hpp, a * b, ?_⟩
    rw [hb, ha]
    ring

NewTheorem Nat.exists_dvd_of_not_prime2

Conclusion "
### 紙に書くとき
> n ≥ 2 とし、2以上で n より小さい数には素因数があると仮定する。n が素数なら n 自身が素因数である。そうでなければ、2 ≤ m < n を満たす n の約数 m を取る。帰納法の仮定により m の素因数 p がある。m = pa、n = mb と書けば n = p(ab) なので、p は n の素因数である。

小さい約数 m についての帰納法の仮定が、次の数の素因数を見つける根拠になりました。
"
