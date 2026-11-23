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
  Hint "`⟨{x}, {hpx}⟩` は反例の存在を示します。`exact {hne} ⟨{x}, {hpx}⟩` で、反例がないという仮定と矛盾させましょう。"
  exact hne ⟨x, hpx⟩

Conclusion "反例がないと仮定すると、任意に取った実数で性質が成り立ちました。これが全称命題の否定と矛盾します。"
