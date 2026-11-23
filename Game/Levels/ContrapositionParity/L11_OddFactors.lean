import Game.Doc.ContrapositionParity
import Game.Levels.ContrapositionParity.L03_NotEvenIsOdd
import Game.Levels.ContrapositionParity.L04_OddNotEven
import Game.Levels.Even.L03_EvenMul

/-- 二つの整数の積が奇数なら、両方の因子も奇数です。 -/
TheoremDoc odd_of_odd_mul_custom as "奇数の積の因子はどちらも奇数"

World "ContrapositionParity"
Level 11
Title "積が奇数なら掛けた二つの整数も奇数"

Introduction "
### 二つの整数を一つずつ調べる
積 `a * b` が奇数だと仮定します。示すことは、`a` が奇数であることと `b` が奇数であることの両方です。結論の `∧` は、この二つを同時に求めています。

前の問題では、元の整数が偶数だと仮定して、その2乗の偶奇を調べました。この問題でも、掛けた二つの整数のうち片方が偶数だと仮定すると、積の偶奇について何が言えるか考えましょう。
"

/-- 二つの整数 `a` と `b` の積が奇数ならば、`a` と `b` はどちらも奇数だと示してください。 -/
Statement odd_of_odd_mul_custom (a b : ℤ) :
    IsOdd (a * b) → (IsOdd a ∧ IsOdd b) := by
  intro hab
  Hint (hidden := true) "`{a}` と `{b}` の奇数性を一つずつ示します。第3問と第4問を使うと、積が奇数のときに、それぞれが偶数だという仮定から矛盾を導く方針が立てられます。"
  constructor
  · apply not_even_is_odd a
    intro ha
    apply odd_not_even_custom (a * b) hab
    exact even_mul a b ha
  · apply not_even_is_odd b
    intro hb
    apply odd_not_even_custom (a * b) hab
    Hint (hidden := true) "第1回の積の定理では、偶数の方を先に掛ける形で使いました。`{b}` が偶数であるとき、ゴールの積をどんな順番に書き換えればこの定理を使えるでしょうか。"
    rw [mul_comm a b]
    exact even_mul b a hb

NewTheorem mul_comm

Conclusion "二つの整数のどちらを偶数と仮定しても積が偶数になるため、積が奇数なら両方が奇数だと示せました。"
