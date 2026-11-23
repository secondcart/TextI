import Game.Doc.Quantifiers

World "Quantifiers"
Level 10
Title "実数に掛けて積が0になる数を選ぶ"

Introduction "
### 掛ける数を考える
任意の実数 `x` に対して、`x * y = 0` を満たす実数 `y` を一つ選ぶ問題です。`∀ x, ∃ y` では `x` に合わせて `y` を選べます。この問題では、同じ `y` がどんな `x` にも使えるかを考えてみましょう。

数字を含む式を整理して等式を示すときは、これまで学んだ `norm_num` が使えます。
"

/-- どの実数 `x` に対しても、`x` に掛けて積が0になる実数 `y` があることを示してください。 -/
Statement : ∀ x : ℝ, ∃ y : ℝ, x * y = 0 := by
  intro x
  Hint (hidden := true) "どのような数に掛けても、積が同じ値になる数を考えてみましょう。"
  use 0
  norm_num

Conclusion "任意の実数について、積が0になるように掛ける数を一つ選ぶことができました。"
