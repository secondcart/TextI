import Game.Doc.Quantifiers

World "Quantifiers"
Level 5
Title "与えられた実数より大きい数を見つける"

Introduction "
### `∀` のあとに `∃` がある命題
`∀ x : ℝ, ∃ y : ℝ, y > x` は「どの実数 `x` に対しても、`x` より大きい実数 `y` がある」と読みます。`∀ x` が先にあるので、`x` を受け取ってから、その値に合わせて `y` を選べます。

`linarith` は、足し算や引き算を含む一次式の等式・不等式を扱うタクティクです。数を選んだあとで、その数が条件を満たすことを示すために使えます。
"

/-- 任意の実数 `x` に対して、`x` より大きい実数 `y` が存在することを示してください。 -/
Statement : ∀ x : ℝ, ∃ y : ℝ, y > x := by
  Hint "`intro x` で、任意の実数を `x` として受け取りましょう。"
  intro x
  Hint "`{x}` に正の数を足すと、`{x}` より大きくなります。たとえば `use {x} + 1` で、条件を確かめる実数を指定できます。"
  use x + 1
  Hint "残ったゴールは `{x} + 1 > {x}` です。`linarith` でこの不等式を示しましょう。"
  linarith

NewTactic linarith

Conclusion "任意に選ばれた実数に対して、それより大きい実数を作ることができました。"
