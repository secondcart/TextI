import Game.Levels.ContradictionIrrationality.L05_SqrtTwoIrrational
import Game.Levels.ContradictionIrrationality.L14_CoprimeSquareThree

/-- 3の平方根は無理数です。既約分数で表せると、分子と分母が両方とも3で割り切れるためです。 -/
TheoremDoc irrational_sqrt_three_custom as "3の平方根は無理数"

World "ContradictionIrrationality"
Level 14
Title "既約分数の矛盾から3の平方根の無理数性を示す"

Introduction "
### 余りによる証明を平方根の問題に結び付ける
`√3` が有理数なら、互いに素な自然数 `p, q` を使って `√3 = p/q` と表せます。等式の両辺を2乗して分母を払うと、前の問題で両立しないと示した条件が得られます。

第9問で使ったこの流れを、`irrational_sqrt_of_coprime_square_ne` という定理にまとめています。どんな自然数に対しても、平方根の無理数性を示すには、まずどの等式が互いに素な条件と矛盾するかを確かめます。
"

/-- 3の平方根が無理数であることを示してください。 -/
Statement irrational_sqrt_three_custom : Irrational (Real.sqrt 3) := by
  Hint (hidden := true) "`irrational_sqrt_of_coprime_square_ne` には、自然数と、その数について互いに素な分子・分母では平方の等式が成り立たないという証明を渡します。後者を前の問題から探しましょう。"
  exact irrational_sqrt_of_coprime_square_ne 3 coprime_square_three_ne

NewTheorem irrational_sqrt_of_coprime_square_ne

Conclusion "余りの計算から分子と分母の共通の約数を導き、既約分数では表せないことを示しました。同じ流れは、別の自然数の平方根を考えるときにも使えます。"
