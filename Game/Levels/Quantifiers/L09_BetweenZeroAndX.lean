import Game.Doc.Quantifiers

World "Quantifiers"
Level 9
Title "0と正の実数の間にある数を選ぶ"

Introduction "
### 0と `x` の間にある数
`x` は任意に与えられた実数で、`0 < x` を仮定として使えます。ゴールの `0 < y ∧ y < x` は、同じ `y` が0より大きく、しかも `x` より小さいという条件です。`x` が決まってから、どんな `y` を選べるか考えましょう。

### タクティクを振り返る
`use` では、存在することを示したい数を指定できます。二つの条件がそろったゴールは `constructor` で分けられます。また、足し算や定数倍を含む不等式では、`linarith` で仮定を活用できます。
"

/-- 正の実数 `x` に対して、0と `x` の間に実数が存在することを示してください。 -/
Statement :
    ∀ x : ℝ, 0 < x →
      ∃ y : ℝ, 0 < y ∧ y < x := by
  intro x h
  Hint (hidden := true) "数直線で0と `{x}` のちょうど真ん中を考えてみましょう。その位置は `{x}` を使ってどんな式で表せるでしょうか。"
  use x / 2
  constructor
  · linarith
  · linarith

Conclusion "与えられた正の実数に合わせて、0との間にある実数を選ぶことができました。"
