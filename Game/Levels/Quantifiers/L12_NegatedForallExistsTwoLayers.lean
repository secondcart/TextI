import Game.Doc.Quantifiers

World "Quantifiers"
Level 12
Title "二つの量化記号を外側から読む"

Introduction "
`R : ℝ → ℝ → Prop` は、実数の組 `x` と `y` について `R x y` という命題を作る条件です。例えば、`x + y = 0` がこの形です。実数 `x` が一つあり、それに対してどの `y` も `R x y` を満たさないと仮定します。

`∀ x, ∃ y, R x y` を否定するには、外側の `∀ x` から始めます。指定した `x` でその仮定を使い、次に残る `∃ y` から `y` とその条件を取り出します。
"

/-- どの実数 `y` も条件 `R x y` を満たさないような実数 `x` があれば、`∀ x, ∃ y, R x y` は偽だと示してください。 -/
Statement (R : ℝ → ℝ → Prop) :
    (∃ x, ∀ y, ¬ R x y) → ¬ (∀ x, ∃ y, R x y) := by
  Hint (hidden := true) "左の仮定から一つの `x` を受け取り、右を否定するために、仮定した全称命題をその `x` に適用しましょう。"
  intro h hall
  rcases h with ⟨x, hx⟩
  rcases hall x with ⟨y, hy⟩
  Hint (hidden := true) "二つ目の量化記号を処理して、`{hy}` と食い違う証明を得られるはずです。"
  exact hx y hy

Conclusion "外側で一つの実数を選び、内側でその実数に合うとされた値を取り出しました。各量化記号に一段ずつ対応させて矛盾を導きました。"
