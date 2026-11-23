import Game.Doc.Counterexamples

World "Counterexamples"
Level 14
Title "2乗する前の不等式を反例で調べる"

Introduction "
### 2乗する前に戻れるか調べる
前の議論では、`x` と `-x` をそれぞれ2乗した結果が等しくなることから、`x ≥ -x` がいつでも成り立つと結論していました。

今回は元の不等式を破る値を一つ選びます。2乗した値が等しくなることと、元の二つの数の大小を比べることを区別して考えましょう。
"

/-- `x ≥ -x` がすべての実数について成り立つという主張を否定してください。 -/
Statement :
    ¬ (∀ x : ℝ, x ≥ -x) := by
  intro h
  Hint (hidden := true) "`x` が0より小さいとき、`-x` はどのような符号になるでしょうか。そのとき二つの数を比べてみましょう。"
  have hbad := h (-1)
  Hint (hidden := true) "仮定 `{hbad}` に現れる左右の値を計算し、その不等式を確かめましょう。"
  norm_num at hbad

Conclusion "2乗した結果が等しくても、元の不等式が成り立たない場合があることを反例で示しました。"
