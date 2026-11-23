import Game.Doc.Induction

open scoped BigOperators

set_option tactic.hygienic true

World "Induction"
Level 11
Title "平方数の和"

Introduction "
### 平方数を順に足す
`Finset.range (n + 1)` には0から `n` までが入ります。左辺ではその一つひとつを2乗して足すので、たとえば `n = 3` なら `0 ^ 2 + 1 ^ 2 + 2 ^ 2 + 3 ^ 2` です。

右辺には自然数の割り算が含まれています。第3問で自然数の和を示したときに、割り算を含む式をどのように扱ったか思い出しましょう。
"

/-- `0` から `n` までの平方数の和について、右辺の公式を証明してください。 -/
Statement (n : ℕ) :
    (∑ i ∈ Finset.range (n + 1), i ^ 2) = n * (n + 1) * (2 * n + 1) / 6 := by
  Hint (hidden := true) "和の6倍が右辺の分子に等しいと示せれば、6で割った商を考えられます。その等式を帰納法で証明する方法を考えましょう。"
  symm
  apply Nat.div_eq_of_eq_mul_right (by norm_num : 0 < 6)
  induction n
  · simp
  · rename_i k ih
    Hint (hidden := true) "新しく加わる平方数は何でしょうか。和全体を6倍した式を整理すると、仮定 `{ih}` が使える部分と、新しい項の6倍に分かれます。"
    rw [Finset.sum_range_succ, mul_add 6, ← ih]
    ring

Conclusion "和の6倍と公式の分子が等しいことを帰納法で示し、自然数の割り算を含む公式を証明しました。"
