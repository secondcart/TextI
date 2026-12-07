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
  Hint (hidden := true) (strict := true) "`{n}` が一つ増えると、和には最後の項だけが足されます。`{n}` で成り立つ不等式を次の段階に使えるか考えましょう。"
  induction n
  Hint (hidden := true) (strict := true) "基底 n=0 では和は0で、右辺は1です。具体的な計算を確認しましょう。"
  norm_num
  rename_i k ih
  Hint (hidden := true) (strict := true) "新しい和を、それまでの和と最後の項に分けてみましょう。それまでの和は帰納法の仮定で評価できます。"
  rw [Finset.sum_range_succ]
  Hint (hidden := true) (strict := true) "帰納法の仮定の両辺に最後の項を足すと何が得られますか。"
  Hint (hidden := true) (strict := true) "中間の値を `({k} + 1) ^ 2 + ({k} + 1)` に選びます。帰納法の仮定 `{ih}` の両辺に `{k} + 1` を足した不等式を示しましょう。`have hleft : (∑ i ∈ Finset.range ({k} + 1), i) + ({k} + 1) < ({k} + 1) ^ 2 + ({k} + 1) := by omega` と書けます。"
  have hleft : (∑ i ∈ Finset.range (k + 1), i) + (k + 1) < (k + 1) ^ 2 + (k + 1) := by omega
  Hint (hidden := true) (strict := true) "中間の値と次の平方の差は非負になりますか。"
  Hint (hidden := true) (strict := true) "次に、中間の値が次の平方以下であることを示します。`have hright : ({k} + 1) ^ 2 + ({k} + 1) ≤ ({k} + 1 + 1) ^ 2 := by nlinarith` と書きましょう。"
  have hright : (k + 1) ^ 2 + (k + 1) ≤ (k + 1 + 1) ^ 2 := by nlinarith
  Hint (hidden := true) (strict := true) "二つの不等式をつなぐと目的の厳密な不等式になります。`omega` で二つの不等式をつなぎましょう。"
  omega


Conclusion "和に足される項は k+1 です。新しい右辺 (k+2)² は、中間の値 (k+1)²+(k+1) よりさらに k+2 だけ大きくなります。帰納法の仮定を使う不等式と平方を比較する不等式を別々に示し、最後に omega でつなぎました。"
