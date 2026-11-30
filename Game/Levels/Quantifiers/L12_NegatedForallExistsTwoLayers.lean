import Game.Doc.Quantifiers

-- Flat Proof: allow one-step auxiliary goals in both Statement and Runner.
set_option linter.oldObtain false

World "Quantifiers"
Level 12
Title "二つの量化記号を外側から読む"

Introduction "
`R : ℝ → ℝ → Prop` は、実数の組 `x` と `y` について `R x y` という命題を作る条件です。例えば、`x + y = 0` がこの形です。実数 `x` が一つあり、それに対してどの `y` も `R x y` を満たさないと仮定します。

`∀ x, ∃ y, R x y` を否定するには、その全称命題が成り立つと仮定し、**反例に相当する `x`** に当てはめます。すると `R x y` を満たす `y` が存在するはずですが、左側の仮定は「どんな `y` についても `¬ R x y`」なので矛盾します。

この問題は `(∃ x, ∀ y, ¬ R x y) → ¬ (∀ x, ∃ y, R x y)` という**一方向**だけを証明します。否定を含む量化記号の同値を何でも自動的に使ってよい、という問題ではありません。
"

/-- どの実数 `y` も条件 `R x y` を満たさないような実数 `x` があれば、`∀ x, ∃ y, R x y` は偽だと示してください。 -/
Statement (R : ℝ → ℝ → Prop) :
    (∃ x, ∀ y, ¬ R x y) → ¬ (∀ x, ∃ y, R x y) := by
  Hint (hidden := true) "まず左の存在命題と、右を否定するための全称命題をそれぞれ仮定し、`rcases` で反例となる `x` を取り出しましょう。"
  intro h hall
  rcases h with ⟨x, hx⟩
  Hint (hidden := true) "`obtain he : ∃ y, R {x} y` を置き、`apply {hall}` で `x` に対する存在命題を導きましょう。"
  obtain he : ∃ y, R x y
  apply hall
  rcases he with ⟨y, hy⟩
  Hint (hidden := true) "`{hx}` はすべての `y` について `¬ R {x} y` です。`obtain hnot : ¬ R {x} {y}` と置き、`apply {hx}` で証明しましょう。"
  obtain hnot : ¬ R x y
  apply hx
  Hint (hidden := true) "`{hnot}` と `{hy}` は矛盾します。`apply {hnot}` の後、`exact {hy}` で証明を閉じましょう。"
  apply hnot
  exact hy

Conclusion "反例の `x` を取り出す → 全称命題をその `x` に当てはめる → 得られた `y` について `R x y` と `¬ R x y` をそろえる、という流れです。量化記号を外側から一段ずつ扱うと、長い命題でも見通しを立てられます。"
