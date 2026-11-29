import Game.Levels.ComprehensiveReview.L11_CoprimeSquareFive
import Game.Levels.ContradictionIrrationality

World "ComprehensiveReview"
Level 12
Title "既約分数との矛盾から5の平方根が無理数と示す"

Introduction "
正の有理数は、分子と分母が互いに素な分数として表せます。5の平方根がそのような分数なら、両辺を2乗して分母を払うと `p ^ 2 = 5 * q ^ 2` が得られます。前問の結果と、この考え方をまとめた第6回の補題を使いましょう。

Theorems で `irrational_sqrt_of_coprime_square_ne` の型を読み、仮定と結論を分けてください。5を指定して `apply` すると、どの条件が残るでしょうか。前問の定理の変数・仮定・結論がその条件と一致することを確認してから証明しましょう。
"

/-- 5の平方根が無理数であることを示してください。 -/
Statement : Irrational (Real.sqrt 5) := by
  Hint (hidden := true) "第6回の既約分数に関する補題が求める条件を Theorems で読み、前の問題の結論がその条件に合うか確かめましょう。"
  apply irrational_sqrt_of_coprime_square_ne 5
  exact coprime_square_five_ne

Conclusion "
紙では、平方根を既約分数 p/q（q≠0）と仮定し、平方を取って分母を払うと p²=5q² となります。5の倍数についての補題を分子と分母に使うと、両方が5で割れるため既約性に反します。したがって √5 は無理数です。Leanの最後の2行は、第6回の一般的な補題の条件を第11問の結果で満たしています。短い証明でも、その背後にある仮定と議論を説明できるようにしましょう。
"
