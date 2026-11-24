import Game.Doc.Quantifiers

World "Quantifiers"
Level 9
Title "0と正の実数の間にある数を選ぶ"

Introduction "
### 0と `x` の間にある数
`x` は任意に与えられた実数で、`0 < x` を仮定として使えます。ゴールの `0 < y ∧ y < x` は、同じ `y` が0より大きく、しかも `x` より小さいという条件です。**`x` は任意の正の実数**であり、具体的な数値に決めてはいけません。`x` が決まってから、どんな `y` を選べるか考えましょう。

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
  Hint (hidden := true) "選んだ数が0より大きく、しかも `{x}` より小さいことを示します。`constructor` で二つの条件に分けましょう。"
  constructor
  · Hint (hidden := true) "`{h} : 0 < {x}` を使い、`linarith` で `0 < {x} / 2` を示しましょう。"
    linarith
  · Hint (hidden := true) "同じ仮定 `{h}` から、`{x} / 2 < {x}` が成り立ちます。`linarith` を使いましょう。"
    linarith

Conclusion "`x > 0` のとき `0 < x / 2 < x` なので、**中点 `x / 2`** を証人に選べます。今回は `x` の値によらず、同じ式で証人を作れました。"
