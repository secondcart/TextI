import Game.Doc.Counterexamples
import Game.Mathlib.ContradictionIrrationality

/-- `Nat.not_prime_mul ha hb` は、二つの自然数がどちらも1と異なるとき、その積が素数でないことを示します。 -/
TheoremDoc Nat.not_prime_mul as "1でない二因子の積は素数でない"

World "Counterexamples"
Level 5
Title "40を反例にして素数についての主張を否定する"

Introduction "
### 因数から反例を確かめる
`∀ n : ℕ, Nat.Prime (n ^ 2 + n + 41)` は、どの自然数を代入しても式の値が素数になるという主張です。前問で計算したように、40を代入すると `41 * 41` となります。41は1と異なるので、これは素数の条件に反します。
"

/-- `40` を使い、式がすべての自然数で素数になるという主張を否定してください。 -/
Statement : ¬ (∀ n : ℕ, Nat.Prime (n ^ 2 + n + 41)) := by
  Hint "`intro h` で、どの自然数を代入しても値が素数だと仮定します。"
  intro h
  Hint "`have hp := {h} 40` で40を代入したときの素数性を取り出します。"
  have hp := h 40
  Hint "`have hf : (40 : ℕ) ^ 2 + 40 + 41 = 41 * 41 := by norm_num` と書き、因数の形を記録します。"
  have hf : (40 : ℕ) ^ 2 + 40 + 41 = 41 * 41 := by norm_num
  Hint "`rw [{hf}] at {hp}` で、素数だと主張している数を積の形に変えます。"
  rw [hf] at hp
  Hint "`Nat.not_prime_mul` に両因子が1でないという証明を渡すと矛盾します。`exact Nat.not_prime_mul (by norm_num) (by norm_num) {hp}` で示します。"
  exact Nat.not_prime_mul (by norm_num) (by norm_num) hp

NewTheorem Nat.not_prime_mul

Conclusion "
紙では、40を代入した値が41²になると計算します。41²は1と自分自身のほかに約数41を持つため、素数ではありません。一つの反例で、すべての自然数についての主張を否定できます。
"
