import Game.Doc.EquivalenceSets

World "ExistenceUniqueness"
Level 6
Title "足して0になる実数はただ一つ"

Introduction "
### 存在と一意性を示す
`∃! x : ℝ, x + a = 0` は、与えられた実数 `a` に対して、足すと0になる実数 `x` がただ一つ存在するという意味です。一次方程式の問題と同じように、まず条件を満たす数を一つ選びます。次に、条件を満たす任意の数が、その選んだ数と等しいと示します。
"

/-- `x + a = 0` を満たす実数 `x` がただ一つ存在することを示してください。 -/
Statement (a : ℝ) :
    ∃! x : ℝ, x + a = 0 := by
  Hint (hidden := true) "数直線で `a` から0へ戻るには、どちら向きにどれだけ移動するでしょうか。その移動を、`a` に足す数で表してみましょう。"
  have h : -a + a = 0 := by ring
  refine ⟨-a, h, ?_⟩
  intro y hy
  Hint (hidden := true) "仮定 `{hy}` にある等式の両辺から `a` を引くと、`{y}` の値がわかります。ゴールとの関係を見比べてみましょう。"
  linarith

Conclusion "足して0になる数を一つ選び、条件を満たす数はすべてその数に等しいと示しました。"
