import Game.Doc.Counterexamples
import Game.Mathlib.ContradictionIrrationality

-- Flat Proof: allow one-step auxiliary goals in both Statement and Runner.
set_option linter.oldObtain false

/-- `Nat.not_prime_mul ha hb` は、二つの自然数がどちらも1と異なるとき、その積が素数でないことを示します。 -/
TheoremDoc Nat.not_prime_mul as "1でない二因子の積は素数でない"

World "Counterexamples"
Level 5
Title "40を反例にして素数についての主張を否定する"

Introduction "
### 因数から反例を確かめる
`Nat.not_prime_mul` は、1と異なる二つの自然数の積が素数ではないことを示す定理です。今回は前問の計算とこの定理を組み合わせます。

`∀ n : ℕ, Nat.Prime (n ^ 2 + n + 41)` は、どの自然数を代入しても式の値が素数になるという主張です。前問で計算したように、40を代入すると `41 * 41` となります。41は1と異なるので、これは素数の条件に反します。
"

/-- `40` を使い、式がすべての自然数で素数になるという主張を否定してください。 -/
Statement : ¬ (∀ n : ℕ, Nat.Prime (n ^ 2 + n + 41)) := by
  Hint "`intro h` で、どの自然数を代入しても値が素数だと仮定します。"
  intro h
  Hint "`obtain hp : Nat.Prime ((40 : ℕ) ^ 2 + 40 + 41)` で、40を代入した場合の素数性を取り出します。続けて `apply h` と書き、全称命題の仮定を使いましょう。"
  obtain hp : Nat.Prime ((40 : ℕ) ^ 2 + 40 + 41)
  apply h
  Hint "`obtain hf : (40 : ℕ) ^ 2 + 40 + 41 = 41 * 41`、続いて `norm_num` と書き、因数の形を記録します。"
  obtain hf : (40 : ℕ) ^ 2 + 40 + 41 = 41 * 41
  norm_num
  Hint "`rw [hf] at hp` で、素数だと主張している数を積の形に変えます。"
  rw [hf] at hp
  Hint "`Nat.not_prime_mul` は、両因子が1でない積が素数ではないと示す定理です。まず `obtain hn : ¬ Nat.Prime (41 * 41)` でこの事実を証明し、`apply hn` と `exact hp` で矛盾を導きましょう。"
  obtain hn : ¬ Nat.Prime (41 * 41)
  apply Nat.not_prime_mul
  norm_num
  norm_num
  apply hn
  exact hp

NewTheorem Nat.not_prime_mul

Conclusion "
紙では、40を代入した値が41²になると計算します。41²は1と自分自身のほかに約数41を持つため、素数ではありません。一つの反例で、すべての自然数についての主張を否定できます。
"
