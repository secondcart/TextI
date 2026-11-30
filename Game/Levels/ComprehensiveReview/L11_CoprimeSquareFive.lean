import Game.Levels.ComprehensiveReview.L10_FiveDvdSquare

-- Flat Proof: allow one-step auxiliary goals in both Statement and Runner.
set_option linter.oldObtain false

/-- 互いに素な自然数 `p` と `q` は `p ^ 2 = 5 * q ^ 2` を満たせません。 -/
TheoremDoc coprime_square_five_ne as "互いに素な二数について平方の比は5にならない"

World "ComprehensiveReview"
Level 11
Title "平方の等式から互いに素という仮定との矛盾を導く"

Introduction "
`Nat.Coprime p q` は、二つの自然数の最大公約数が1であるという意味です。`p ^ 2 = 5 * q ^ 2` を仮定し、まず `p` が5で割り切れることを前問から導きます。次に、同じ性質を `q` に使える等式を作りましょう。
"

/-- 互いに素な自然数 `p` と `q` について、`p ^ 2 = 5 * q ^ 2` が成り立たないと示してください。 -/
Statement coprime_square_five_ne (p q : ℕ) (hcop : Nat.Coprime p q) :
    p ^ 2 ≠ 5 * q ^ 2 := by
  Hint (hidden := true) "等式の右辺は5の倍数です。前問を使うと、`p` 自身も5の倍数に書けます。"
  intro h
  have hp2 : 5 ∣ p ^ 2 := ⟨q ^ 2, h⟩
  have hp : 5 ∣ p := five_dvd_of_square_nat p hp2
  obtain ⟨k, rfl⟩ := hp
  Hint (hidden := true) "`obtain ⟨k, rfl⟩ := hp` によって p が 5*k に置き換わり、仮定 h と hcop も更新されています。平方を展開し、q の平方が5の倍数になる等式を作りましょう。"
  obtain hid : (5 * k) ^ 2 = 5 * (5 * k ^ 2)
  ring
  obtain hqeq : q ^ 2 = 5 * k ^ 2
  linarith only [h, hid]
  have hq2 : 5 ∣ q ^ 2 := ⟨k ^ 2, hqeq⟩
  have hq : 5 ∣ q := five_dvd_of_square_nat q hq2
  Hint (hidden := true) "5は両方の数を割り切ります。二つの数の最大公約数について何が言えるでしょうか。"
  have hgcd : 5 ∣ Nat.gcd (5 * k) q := Nat.dvd_gcd ⟨k, rfl⟩ hq
  obtain hgcd_one : Nat.gcd (5 * k) q = 1
  exact hcop
  rw [hgcd_one] at hgcd
  norm_num at hgcd

Conclusion "5が分子と分母の両方を割ると分かりました。その結果は、最大公約数が1という仮定と矛盾します。"
