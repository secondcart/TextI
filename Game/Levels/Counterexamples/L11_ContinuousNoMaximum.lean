import Game.Doc.Counterexamples
import Game.Mathlib.RealContinuity

World "Counterexamples"
Level 13
Title "最大値をとらない連続関数"

Introduction "
### 連続関数の最大値
`f : ℝ → ℝ` は、実数を入力して実数を返す関数です。入力できる範囲は実数全体です。`Continuous f` は、入力をある点に近づけたときに出力もその点での値に近づく、という連続性を表します。

`∃ m : ℝ, ∀ x : ℝ, f x ≤ f m` は、どの入力 `x` の値も `f m` 以下となるような `m` がある、つまり `f` が最大値をとるという意味です。どの入力を選んでも、さらに大きな値が得られるような連続関数を考えてみましょう。
"

/-- 実数全体で定義された連続関数が、必ずしも最大値をとらないことを示してください。 -/
Statement :
    ¬ (∀ f : ℝ → ℝ, Continuous f → ∃ m : ℝ, ∀ x : ℝ, f x ≤ f m) := by
  intro h
  Hint (hidden := true) "入力と出力が同じになる関数を考えてみましょう。その関数が連続であることをどの定理で確かめられるでしょうか。"
  obtain ⟨m, hm⟩ := h (fun x : ℝ => x) continuous_id
  Hint (hidden := true) "仮定 `{hm}` に入れる値として、`{m}` より大きい実数を一つ考えましょう。"
  have hbad : m + 1 ≤ m := hm (m + 1)
  linarith

NewTheorem continuous_id

Conclusion "入力と同じ値を返す関数では、どの入力を選んでもさらに大きな値が得られます。"
