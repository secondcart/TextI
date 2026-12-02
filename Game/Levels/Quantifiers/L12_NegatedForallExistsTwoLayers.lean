import Game.Doc.Quantifiers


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
  Hint (hidden := true) "まず左の存在命題と、右を否定するための全称命題を仮定します。`intro h hall` と入力しましょう。名前は自由です。"
  intro h hall
  Hint (hidden := true) "存在の仮定 `{h}` から反例となる実数と、その実数の性質を取り出します。`rcases {h} with ⟨x, hx⟩` と入力しましょう。"
  rcases h with ⟨x, hx⟩
  Hint (hidden := true) (strict := true) "全称命題 `{hall}` を `{x}` に当てはめると、条件を満たす `y` の存在が得られます。`have he : ∃ y, {R} {x} y := by apply {hall}` と書きましょう。"
  have he : ∃ y, R x y := by apply hall
  Hint (hidden := true) (strict := true) "補助命題 `{he}` は存在命題です。`rcases {he} with ⟨y, hy⟩` で、その実数と条件を取り出しましょう。"
  rcases he with ⟨y, hy⟩
  Hint (hidden := true) (strict := true) "仮定 `{hx}` を `{y}` に当てはめると、その条件の否定が得られます。`have hnot : ¬ {R} {x} {y} := by apply {hx}` と入力しましょう。"
  have hnot : ¬ R x y := by apply hx
  Hint (hidden := true) "`{hnot}` は `{R} {x} {y}` ならば `False` という仮定です。`apply {hnot}` でゴールを `{R} {x} {y}` に変えましょう。"
  apply hnot
  Hint (hidden := true) "ゴールと同じ命題の証明 `{hy}` があるので、`exact {hy}` で閉じましょう。"
  exact hy

Conclusion "反例の `x` を取り出す → 全称命題をその `x` に当てはめる → 得られた `y` について `R x y` と `¬ R x y` をそろえる、という流れです。量化記号を外側から一段ずつ扱うと、長い命題でも見通しを立てられます。"
