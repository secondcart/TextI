import Game.Doc.Counterexamples
import Game.Mathlib.Irrational
import Game.Levels.Counterexamples.L09_PositiveSquareThreeAtMostOne

World "Counterexamples"
Level 10
Title "2乗が3になる正の実数はただ一つ"

Introduction "
### 存在を示してから一意性を証明する
前問では、2乗すると3になる正の実数が二つあれば等しいことを示しました。今回の `∃!` には、そのような実数が実際にあるという主張も含まれます。

まず候補 `Real.sqrt 3` が正で、その2乗が3になることを確かめます。次に前問の結果を使って、条件を満たす任意の実数がこの候補と等しいことを示しましょう。
"

/-- 正で、2乗すると3になる実数がただ一つ存在することを示してください。 -/
Statement : ∃! x : ℝ, 0 < x ∧ x ^ 2 = 3 := by
  Hint "`Real.sqrt_pos` は `0 < Real.sqrt x ↔ 0 < x` を示す定理です。左向きの証明を `.mpr` で選び、`have hpos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)` と書きましょう。"
  have hpos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  Hint "3が非負であることから、平方根の2乗が3になることを示せます。`have hsq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)` と入力しましょう。"
  have hsq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  Hint "`refine ⟨Real.sqrt 3, ⟨{hpos}, {hsq}⟩, ?_⟩` で、候補と二つの条件の証明を渡しましょう。`?_` のところに一意性のゴールが残ります。"
  refine ⟨Real.sqrt 3, ⟨hpos, hsq⟩, ?_⟩
  Hint "前の問題で示した `positive_square_three_at_most_one` に、任意の候補と平方根の条件を渡しましょう。"
  intro y hy
  exact positive_square_three_at_most_one y (Real.sqrt 3) hy ⟨hpos, hsq⟩

Conclusion "
紙では、3の正の平方根を具体的に挙げて存在を示します。次に、条件を満たす二つの数が一致するという前問の結果を使います。候補を挙げた部分と、どの候補も一致すると示した部分が、それぞれ存在と一意性に対応します。
"
