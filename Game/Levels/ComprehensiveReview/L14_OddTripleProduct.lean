import Game.Doc.ProofPlanning
import Game.Levels.ContrapositionParity

World "ComprehensiveReview"
Level 14
Title "三つの整数の積が奇数なら各因子も奇数になる"

Introduction "三つの整数 a, b, c の積が奇数であるとします。これまで二つの整数について学んだ性質を使って、三つの因子の偶奇を調べましょう。"

/-- 三つの整数の積が奇数なら、三つの因子もすべて奇数であることを示してください。 -/
Statement (a b c : ℤ) : IsOdd (a * b * c) → IsOdd a ∧ IsOdd b ∧ IsOdd c := by
  Hint (hidden := true) (strict := true) "積 a*b*c は (a*b)*c です。二つの因子について証明した定理をどのように繰り返し使えるでしょうか。"
  intro h
  Hint (hidden := true) (strict := true) "`rcases odd_of_odd_mul_custom ({a} * {b}) {c} {h} with ⟨hab, hc⟩` で二つの情報を取り出せます。"
  rcases odd_of_odd_mul_custom (a * b) c h with ⟨hab, hc⟩
  Hint (hidden := true) (strict := true) "残る積 a*b に同じ定理を適用しましょう。"
  rcases odd_of_odd_mul_custom a b hab with ⟨ha, hb⟩
  exact ⟨ha, hb, hc⟩

Conclusion "積を (a*b)*c と見て第5回の定理を使い、さらに a*b に同じ定理を使いました。以前の証明を一から繰り返さず、証明済みの性質を組み合わせて対象を広げました。"
