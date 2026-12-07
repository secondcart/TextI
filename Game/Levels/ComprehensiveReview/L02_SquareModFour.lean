import Game.Levels.ContradictionIrrationality
import Game.Doc.ProofPlanning

/--
**Leanでの定理名：** `square_mod_four`

### 数学的な意味

自然数 n の平方の4による余りは0または1です。

### 使用例

```lean
exact square_mod_four n
```
-/
TheoremDoc square_mod_four as "平方を4で割った余りは0または1（square_mod_four）"

World "ComprehensiveReview"
Level 2
Title "平方を4で割った余りを調べる"

Introduction "自然数の平方を4で割った余りはどのような値を取り得るでしょうか。第6回の余りによる場合分けを応用します。この結果は後の問題でも利用できます。"

/-- 自然数の平方を4で割った余りが0または1であることを示してください。 -/
Statement square_mod_four (n : ℕ) : n ^ 2 % 4 = 0 ∨ n ^ 2 % 4 = 1 := by
  Hint (hidden := true) (strict := true) "元の数を4で割った余りには、どんな可能性がありますか。"
  Hint (hidden := true) (strict := true) "余りの範囲を利用して四つの場合を列挙しましょう。"
  Hint (hidden := true) (strict := true) "`have hc : {n} % 4 = 0 ∨ {n} % 4 = 1 ∨ {n} % 4 = 2 ∨ {n} % 4 = 3 := by omega` と書けます。"
  have hc : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  Hint (hidden := true) (strict := true) "四つの余りについて順に証明します。`rcases {hc} with h0 | h1 | h2 | h3` を使えます。"
  rcases hc with h0 | h1 | h2 | h3
  Hint (hidden := true) (strict := true) "余り0の平方は余り0です。選言のどちらを示しますか。"
  left
  Hint (hidden := true) (strict := true) "平方の余りを元の数の余りに直します。`rw [Nat.pow_mod, {h0}]` と書けます。"
  rw [Nat.pow_mod, h0]
  Hint (hidden := true) (strict := true) "余り1の平方は余り1です。"
  right
  rw [Nat.pow_mod, h1]
  Hint (hidden := true) (strict := true) "余り2の平方を4で割ると余りはいくつですか。"
  left
  rw [Nat.pow_mod, h2]
  Hint (hidden := true) (strict := true) "余り3の平方を4で割ると余りはいくつですか。"
  right
  rw [Nat.pow_mod, h3]

Conclusion "元の数の余りが0、1、2、3のとき、平方の余りは順に0、1、0、1です。平方の余りに可能な値を制限する定理を得ました。第10問で二つの平方に適用します。"
