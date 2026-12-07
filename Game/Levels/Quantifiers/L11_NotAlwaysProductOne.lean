import Game.Doc.Quantifiers

World "Quantifiers"
Level 11
Title "積を1にできない実数がある"

Introduction "
### 否定を内側へ移して、反例を探す
`∀ x : ℝ, ∃ y : ℝ, x * y = 1` は、「どの実数 `x` にも、掛けて積を1にできる実数 `y` がある」という主張です。今回は、この主張を否定します。

まず `push Not` を使うと、証明したい命題は次の形に変わります。

`∃ x : ℝ, ∀ y : ℝ, x * y ≠ 1`

これは「**どんな実数 `y` を選んでも、積が1にならない実数 `x` が少なくとも一つある**」という意味です。否定を内側へ移すと、`∀` と `∃` が入れ替わり、最後の `=` は `≠` になります。

第7問で紹介した `push Not` を、今回は実際に使ってみましょう。まず反例の `x` を `use` で選び、その後は任意の `y` を `intro` で受け取ります。どんな数を掛けても積が0になる数に注目してください。最後は `norm_num` で計算を確かめます。

なお、一般に `¬ (∀ x, P x)` から `∃ x, ¬ P x` への変形には、古典論理を用います。
"

/-- どんな実数を掛けても積が1にならない実数を見つけ、もとの主張を否定してください。 -/
Statement : ¬ (∀ x : ℝ, ∃ y : ℝ, x * y = 1) := by
  Hint (hidden := true) "外側の `¬` を内側へ移すと、反例を存在命題として示せます。`push Not` を使ってみましょう。"
  push Not
  Hint (hidden := true) "ゴールは `∃ x : ℝ, ∀ y : ℝ, x * y ≠ 1` です。どんな数を掛けても積が0になる `x` を `use` で選びましょう。"
  use 0
  Hint (hidden := true) "次はすべての実数 `y` について示します。`intro y` で任意の `y` を受け取りましょう。"
  intro y
  Hint (hidden := true) "残るのは `0 * {y} ≠ 1` です。`0 * {y} = 0` を計算すれば示せます。`norm_num` を使いましょう。"
  norm_num

-- Lean4Game checks the `Not` keyword of `push Not` against the tactic inventory.
/-- `push Not` の `Not` は、内側に移す対象が否定であることを指定します。 -/

TacticDoc «Not»
NewTactic push
NewHiddenTactic «Not»

Conclusion "
### 紙に書く証明
`x = 0` とする。任意の実数 `y` に対して `0 * y = 0 ≠ 1` だから、`x * y = 1` を満たす `y` は存在しない。したがって「すべての実数 `x` について、`x * y = 1` を満たす実数 `y` が存在する」という命題は成り立たない。

Leanでは `push Not` で否定を内側へ移し、`use 0` で反例を選び、`intro y` で任意の `y` を受け取り、`norm_num` で最後の計算を確認しました。**`∃ x, ∀ y` では、最初に一つ選んだ `x` が、すべての `y` に対して条件を満たす必要がある**ことがポイントです。
"
