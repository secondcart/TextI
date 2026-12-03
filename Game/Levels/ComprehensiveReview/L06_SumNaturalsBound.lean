import Game.Doc.ProofPlanning

open scoped BigOperators

set_option tactic.hygienic true

/--
**Leanでの定理名：** `lt_of_lt_of_le`

### 数学的な意味

`lt_of_lt_of_le` は `a < b` と `b ≤ c` から `a < c` を示します。`refine lt_of_lt_of_le (b := t) ?_ ?_` で中間の値 `t` を指定できます。

### 使用例

`hab : a < b` と `hbc : b ≤ c` があるとき、次のように書けます。

```lean
exact lt_of_lt_of_le hab hbc
```

ゴール `a < c` を示します。

変数や仮定の名前は例です。実際のゴールに合わせて読み替えてください。
-/
TheoremDoc lt_of_lt_of_le as "厳密な不等式と等号を含む不等式をつなぐ（lt_of_lt_of_le）"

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
  Hint (hidden := true) "`{n}` が一つ増えると、和には最後の項だけが足されます。`{n}` で成り立つ不等式を次の段階に使えるか考えましょう。"
  induction n
  norm_num
  rename_i k ih
  Hint (hidden := true) "新しい和を、それまでの和と最後の項に分けてみましょう。それまでの和は帰納法の仮定で評価できます。"
  rw [Finset.sum_range_succ]
  Hint (hidden := true) "中間の値 `({k} + 1) ^ 2 + ({k} + 1)` を選び、`refine lt_of_lt_of_le (b := ({k} + 1) ^ 2 + ({k} + 1)) ?_ ?_` で二つの不等式に分けましょう。"
  refine lt_of_lt_of_le (b := (k + 1) ^ 2 + (k + 1)) ?_ ?_
  Hint (hidden := true) "第一のゴールは帰納法の仮定の両辺に `k + 1` を加えた不等式です。`omega` で示しましょう。"
  omega
  Hint (hidden := true) "第二のゴールでは `(k + 1) ^ 2 + (k + 1)` と `(k + 1 + 1) ^ 2` を比較します。`nlinarith` で示しましょう。"
  nlinarith

NewTheorem lt_of_lt_of_le

Conclusion "
和に足される項は k+1 です。右辺は (k+1)²+(k+1)+(k+2) に増えるので、それよりさらに k+2 だけ大きくなります。`lt_of_lt_of_le` で中間の値 `(k+1)²+(k+1)` を選びました。帰納法の仮定から得られる厳密な不等式は `omega` で、平方の比較は `nlinarith` で示しました。
"
