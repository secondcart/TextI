import Game.Doc.ProofPlanning
import Game.Levels.ContrapositionParity.L11_OddFactors

World "ComprehensiveReview"
Level 14
Title "奇数の積について逆向きの命題を調べる"

Introduction "
前問では、二つの整数が奇数なら積も奇数であることを示しました。その逆は「積が奇数なら二つの整数も奇数である」です。各因子の偶奇に注目するとどんな証明ができるか、第5回で示した定理を探して考えましょう。
"

/-- 積が奇数ならば、二つの因子がどちらも奇数であることを示してください。 -/
Statement (a b : ℤ) : IsOdd (a * b) → IsOdd a ∧ IsOdd b := by
  Hint (hidden := true) "片方が偶数だと仮定すると積の偶奇が決まります。第5回でこの矛盾を使った定理を探しましょう。"
  exact odd_of_odd_mul_custom a b

Conclusion "積が奇数であることから、どちらの因子も偶数ではあり得ないと分かります。前問と合わせ、両方向の主張が成り立ちます。"
