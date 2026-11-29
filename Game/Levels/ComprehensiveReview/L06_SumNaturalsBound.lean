import Game.Doc.ProofPlanning

open scoped BigOperators

set_option tactic.hygienic true

World "ComprehensiveReview"
Level 6
Title "0からnまでの和を平方と比べる"

Introduction "
### 自然数の和の不等式
`Finset.range (n + 1)` は0から `n` までの自然数の集合です。左辺はその要素をすべて足した値で、右辺は `(n + 1) ^ 2` です。この二つを、任意の自然数 `n` について比較します。`<` は両辺が等しい場合を含まないので、和が右辺より小さいと示しましょう。

第9回で有限和を扱った証明を思い出し、今回の不等式に使えそうな考え方を選びましょう。
"

/-- 0から `n` までの自然数の和が `(n + 1) ^ 2` より小さいことを示してください。 -/
Statement (n : ℕ) :
    (∑ i ∈ Finset.range (n + 1), i) < (n + 1) ^ 2 := by
  Hint (hidden := true) "`n` が一つ増えると、和には最後の項だけが足されます。`n` で成り立つ不等式を次の段階に使えるか考えましょう。"
  induction n
  · norm_num
  · rename_i k ih
    Hint (hidden := true) "新しい和を、それまでの和と最後の項に分けてみましょう。それまでの和は帰納法の仮定で評価できます。"
    rw [Finset.sum_range_succ]
    Hint (hidden := true) "右辺の平方を展開し、一つ前の平方からどれだけ増えるかを考えましょう。その増加分は、最後に足した項より大きくなります。"
    have hid : (k + 1 + 1) ^ 2 = (k + 1) ^ 2 + (k + 1) + (k + 2) := by
      ring
    rw [hid]
    omega

Conclusion "
和に足される項は k+1 です。右辺は (k+1)²+(k+1)+(k+2) に増えるので、それよりさらに k+2 だけ大きくなります。`ring` でこの等式を示してから `omega` で帰納法の仮定と自然数の性質を組み合わせました。
"
