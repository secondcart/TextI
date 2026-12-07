import Game.Doc.ContradictionIrrationality

World "ContradictionIrrationality"
Level 3
Title "全称命題が偽なら反例がある"

Introduction "
### 全称命題の否定を内側へ移す
`P : ℝ → Prop` は、実数 `x` ごとに命題 `P x` を割り当てます。`¬ (∀ x, P x)` は、この性質がすべての実数で成り立つという主張を否定します。ゴール `∃ x, ¬ P x` は、その性質が成り立たない実数があるという主張です。

そのような実数が一つもないと仮定して、任意の実数で `P x` が成り立つことを示しましょう。すると、最初の仮定と矛盾します。
"

/-- すべての実数について `P` が成り立つという主張の否定から、`P` が成り立たない実数の存在を示してください。 -/
Statement (P : ℝ → Prop) : ¬ (∀ x, P x) → ∃ x, ¬ P x := by
  Hint "`intro h` で、すべての値で `{P}` が成り立つという命題の否定を受け取ります。"
  intro h
  Hint "反例が一つもない場合を仮定するため、`by_contra hne` と書きます。"
  by_contra hne
  Hint "`apply {h}` で、矛盾を導くために示すべきことを `∀ x, {P} x` に切り替えましょう。"
  apply h
  Hint "`intro x` で任意の実数を受け取りましょう。"
  intro x
  Hint "`by_contra hpx` で `{P} {x}` の否定を仮定しましょう。"
  by_contra hpx
  Hint "`{hne}` は反例が存在しないという仮定です。まず `apply {hne}` で、反例 `∃ x, ¬ {P} x` を示すゴールに切り替えます。"
  apply hne
  Hint "`⟨{x}, {hpx}⟩` は「反例の値 `{x}` と、その値では `{P}` が成り立たない証明」の組です。`exact ⟨{x}, {hpx}⟩` と入力しましょう。"
  exact ⟨x, hpx⟩

Conclusion "「反例が存在しない」と仮定し、任意の `x` で `P x` を示そうとしました。さらに `¬ P x` を仮定すると、`x` 自体が反例となり矛盾します。この向きの `¬∀ → ∃¬` を一般の命題について導くときには古典論理を使います。例えば `P x` が `0 ≤ x` なら、`¬∀x, 0 ≤ x` は「0未満の実数が少なくとも一つある」という主張です。"
