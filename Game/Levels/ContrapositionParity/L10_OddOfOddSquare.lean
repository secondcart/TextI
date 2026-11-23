import Game.Doc.ContrapositionParity
import Game.Levels.ContrapositionParity.L03_NotEvenIsOdd
import Game.Levels.ContrapositionParity.L04_OddNotEven
import Game.Levels.Even.L03_EvenMul

/-- 整数の2乗が奇数なら、元の整数も奇数です。 -/
TheoremDoc odd_of_odd_square_custom as "2乗が奇数なら元の整数も奇数"

World "ContrapositionParity"
Level 10
Title "2乗が奇数なら元の整数も奇数"

Introduction "
### これまでに証明した定理を使う
`IsOdd (n ^ 2) → IsOdd n` は、整数 `n` の2乗が奇数であると仮定して、`n` も奇数だと示す問題です。第3問と第4問では、整数の偶奇とその否定の関係を証明しました。

第1回では、偶数と整数の積について調べました。`n ^ 2` を同じ整数どうしの積と見ると、そのときの結果をどう使えるでしょうか。
"

/-- 整数 `n` の2乗が奇数ならば、`n` が奇数であることを示してください。 -/
Statement odd_of_odd_square_custom (n : ℤ) :
    IsOdd (n ^ 2) → IsOdd n := by
  intro hodd_sq
  Hint (hidden := true) "`{n}` が偶数でないと示せれば、第3問の定理で奇数だと結論できます。`{n}` が偶数だと仮定すると、その2乗の偶奇について何が言えるでしょうか。"
  apply not_even_is_odd n
  intro heven
  apply odd_not_even_custom (n ^ 2) hodd_sq
  Hint (hidden := true) "第1回の積についての定理に注目しましょう。ゴールにある2乗を掛け算に書き換えると、仮定 `{heven}` をその定理に使えます。"
  rw [pow_two]
  exact even_mul n n heven

NewTheorem pow_two

Conclusion "元の整数が偶数だと仮定すると、その2乗も偶数になり、2乗が奇数であるという仮定と矛盾します。この矛盾から元の整数が奇数であると示しました。"
