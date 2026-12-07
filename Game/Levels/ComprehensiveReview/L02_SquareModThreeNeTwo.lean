import Game.Doc.ProofPlanning
import Game.Levels.ContradictionIrrationality

/--
**Leanでの定理名：** `square_mod_three_ne_two`

### 数学的な意味

自然数の平方を3で割った余りは2になりません。

### 使用例

```lean
exact square_mod_three_ne_two n
```

自然数 n について `n ^ 2 % 3 ≠ 2` を示します。
-/
TheoremDoc square_mod_three_ne_two as "平方を3で割った余りは2にならない（square_mod_three_ne_two）"

World "ComprehensiveReview"
Level 2
Title "平方を3で割った余りが2になることはない"

Introduction "自然数 n の平方について、3で割った余りが2になることはあるでしょうか。以前の剰余の計算を思い出して、否定命題を証明しましょう。"

/-- 自然数 n の平方を3で割った余りは2にならないことを示してください。 -/
Statement square_mod_three_ne_two (n : ℕ) : n ^ 2 % 3 ≠ 2 := by
  Hint (hidden := true) "平方の余りは元の数の余りから求められます。どの余りを調べれば十分でしょうか。"
  intro h
  Hint (hidden := true) (strict := true) "余りの場合分けを準備します。`have hc : {n} % 3 = 0 ∨ {n} % 3 = 1 ∨ {n} % 3 = 2 := by omega` と書けます。"
  have hc : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hc with h0 | h1 | h2
  Hint (hidden := true) (strict := true) "余り0の場合、`have hr : {n} ^ 2 % 3 = 0 := by rw [Nat.pow_mod, {h0}]` で平方の余りを確かめます。"
  have hr : n ^ 2 % 3 = 0 := by rw [Nat.pow_mod, h0]
  omega
  Hint (hidden := true) (strict := true) "余り1の場合、`have hr : {n} ^ 2 % 3 = 1 := by rw [Nat.pow_mod, {h1}]` と書けます。"
  have hr : n ^ 2 % 3 = 1 := by rw [Nat.pow_mod, h1]
  omega
  Hint (hidden := true) (strict := true) "余り2の場合も平方の余りは1です。`have hr : {n} ^ 2 % 3 = 1 := by rw [Nat.pow_mod, {h2}]` と書けます。"
  have hr : n ^ 2 % 3 = 1 := by rw [Nat.pow_mod, h2]
  omega

Conclusion "平方の余りとして可能なのは0と1だけです。第6回では整除関係を導くために余りを調べましたが、今回は平方の取り得る値を制限するために使いました。この結果は第10問でも利用できます。"
