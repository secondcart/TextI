import Game.Doc.ProofPlanning
import Game.Mathlib.ContradictionIrrationality

/-- 自然数の平方が5で割り切れるなら、もとの数も5で割り切れます。 -/
TheoremDoc five_dvd_of_square_nat as "平方が5の倍数なら元の自然数も5の倍数"

World "ComprehensiveReview"
Level 10
Title "5で割った余りから平方の性質を調べる"

Introduction "
`n % 5` は、自然数 `n` を5で割った余りです。もとの数の余りと、平方の余りを比べます。これを使って、平方が5の倍数になるのはどの場合か考えましょう。
"

/-- 自然数 `n` の平方が5で割り切れるとき、`n` も5で割り切れることを示してください。 -/
Statement five_dvd_of_square_nat (n : ℕ) (h : 5 ∣ n ^ 2) : 5 ∣ n := by
  Hint (hidden := true) "もとの数の余りは0から4までのいずれかです。それぞれを2乗し、平方を5で割った余りを調べましょう。"
  rcases h with ⟨m, hm⟩
  have hc : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
  rcases hc with h0 | h1 | h2 | h3 | h4
  · omega
  · have hr : n ^ 2 % 5 = 1 := by rw [Nat.pow_mod, h1]
    omega
  · have hr : n ^ 2 % 5 = 4 := by rw [Nat.pow_mod, h2]
    omega
  · have hr : n ^ 2 % 5 = 4 := by rw [Nat.pow_mod, h3]
    omega
  · have hr : n ^ 2 % 5 = 1 := by rw [Nat.pow_mod, h4]
    omega

Conclusion "平方の余りが0になるのは、元の数の余りが0の場合です。この性質を分子と分母の両方に使います。"
