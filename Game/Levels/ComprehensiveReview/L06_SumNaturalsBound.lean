import Game.Doc.ProofPlanning

open scoped BigOperators

set_option tactic.hygienic true

/--
**Leanでの定理名：** `lt_of_lt_of_le`

### 数学的な意味

`lt_of_lt_of_le` は `a < b` と `b ≤ c` から `a < c` を示します。二つの不等式の証明を順に渡すと、共通する中間の値を Lean が推論します。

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
  Hint (hidden := true) (strict := true) "中間の値を `({k} + 1) ^ 2 + ({k} + 1)` に選びます。帰納法の仮定 `{ih}` の両辺に `{k} + 1` を足した不等式を示しましょう。`have hleft : (∑ i ∈ Finset.range ({k} + 1), i) + ({k} + 1) < ({k} + 1) ^ 2 + ({k} + 1) := by omega` と書けます。"
  have hleft : (∑ i ∈ Finset.range (k + 1), i) + (k + 1) < (k + 1) ^ 2 + (k + 1) := by omega
  Hint (hidden := true) (strict := true) "次に、中間の値が次の平方以下であることを示します。`have hright : ({k} + 1) ^ 2 + ({k} + 1) ≤ ({k} + 1 + 1) ^ 2 := by nlinarith` と書きましょう。"
  have hright : (k + 1) ^ 2 + (k + 1) ≤ (k + 1 + 1) ^ 2 := by nlinarith
  Hint (hidden := true) "二つの不等式をつなぐと目的の厳密な不等式になります。`exact lt_of_lt_of_le {hleft} {hright}` と入力しましょう。"
  exact lt_of_lt_of_le hleft hright

NewTheorem lt_of_lt_of_le

Conclusion "
和に足される項は k+1 です。新しい右辺 `(k+2)²` は、中間の値 `(k+1)²+(k+1)` よりさらに k+2 だけ大きくなります。帰納法の仮定から得られる厳密な不等式 `hleft` は `omega` で、平方の比較 `hright` は `nlinarith` で示し、最後に `lt_of_lt_of_le` でつなぎました。

### 発展的な別解：中間の値を直接指定する
`rw [Finset.sum_range_succ]` の後の最後の3行は、次の3行でも書けます。

```lean
refine lt_of_lt_of_le (b := (k + 1) ^ 2 + (k + 1)) ?_ ?_
omega
nlinarith
```

`refine` は `⟨...⟩` の形に限らず、定理を部分的に適用する場合にも使えます。`(b := t)` は名前付き引数で、定理の中間の値 `b` に `t` を指定する記法です。二つの `?_` は、それぞれこれから証明する命題を残します。模範解答のように補助命題を別々に証明する方法でも構いません。
"
