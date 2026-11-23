import Game.Doc.EquivalenceSets

World "ExistenceUniqueness"
Level 1
Title "2次方程式を満たす数を一つ選ぶ"

Introduction "
### 存在を示すために候補を探す
`∃ x : ℝ, x ^ 2 - 5 * x + 6 = 0` は、この等式を満たす実数があるという主張です。条件を満たす数を一つ選び、実際に代入して確かめると証明できます。

式を `(x - 2) * (x - 3)` と書くと、`x = 2` で片方の因子が0になります。`use` でこの値を選び、`norm_num` で代入後の等式を確かめましょう。
"

/-- `x ^ 2 - 5 * x + 6 = 0` を満たす実数 `x` があることを示してください。 -/
Statement : ∃ x : ℝ, x ^ 2 - 5 * x + 6 = 0 := by
  Hint "`use 2` と書き、等式を確かめる値を `2` に決めましょう。"
  use 2
  Hint "残ったのは `2 ^ 2 - 5 * 2 + 6 = 0` という数値の等式です。`norm_num` で確かめましょう。"
  norm_num

Conclusion "条件を満たす値を一つ選び、代入して等式を証明しました。"
