import Game.Doc.ReadableProofs

World "ReadableProofs"
Level 6
Title "受け取った実数に応じて次の数を選ぶ"

Introduction "
### 選ぶ値が何に依存するかを示す
`∀ x : ℝ, ∃ y : ℝ, x < y` は、どの実数 `x` に対しても、それより大きい実数 `y` があるという意味です。先に `intro x` で任意の `x` を受け取ると、その `x` を用いて `y = x + 1` を選べます。

コードでこの順序をたどると、`y` の値が `x` に応じて決まることを読めます。値を決めたあとで、その値が不等式を満たすことを示します。
"

/-- 任意の実数 `x` に対し、`x < y` を満たす実数 `y` が存在することを示してください。 -/
Statement :
    ∀ x : ℝ, ∃ y : ℝ, x < y := by
  Hint "`intro x` で任意の実数 `x` を受け取りましょう。"
  intro x
  Hint "`refine ⟨{x} + 1, ?_⟩` で、受け取った `{x}` より1大きい実数を `y` に選びましょう。"
  refine ⟨x + 1, ?_⟩
  Hint "残った `x < x + 1` を `linarith` で示しましょう。"
  linarith

Conclusion "`intro x` で受け取った実数に応じて、`refine ⟨x + 1, ?_⟩` で証人を選びました。先にどの `x` について考えるかを決めてから `y` を選べる点が、`∀ x, ∃ y` という量化順序の重要なところです。最後の `linarith` は `x < x + 1` を確認しています。"
