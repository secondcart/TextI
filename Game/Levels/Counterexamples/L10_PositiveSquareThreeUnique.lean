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

`Real.sqrt_pos` は `0 < Real.sqrt x ↔ 0 < x` という同値を与える定理です。`.mpr` は同値の右側から左側を示す方向を取り出します。また、`Real.sq_sqrt` は、0以上の数の平方根を2乗すると元の数に戻るという定理です。
"

/-- 正で、2乗すると3になる実数がただ一つ存在することを示してください。 -/
Statement : ∃! x : ℝ, 0 < x ∧ x ^ 2 = 3 := by
  Hint (strict := true) "補助命題は証明と一緒に入力します。`have hpos : 0 < Real.sqrt 3 := by apply Real.sqrt_pos.mpr; norm_num` と書きましょう。完了すると名前の付いた事実を元のゴールで利用できます。"
  have hpos : 0 < Real.sqrt 3 := by apply Real.sqrt_pos.mpr; norm_num
  Hint (strict := true) "補助命題は証明と一緒に入力します。`have hsq : (Real.sqrt 3) ^ 2 = 3 := by apply Real.sq_sqrt; norm_num` と書きましょう。完了すると名前の付いた事実を元のゴールで利用できます。"
  have hsq : (Real.sqrt 3) ^ 2 = 3 := by apply Real.sq_sqrt; norm_num
  Hint "`refine ⟨Real.sqrt 3, ⟨{hpos}, {hsq}⟩, ?_⟩` で、候補と二つの条件の証明を渡しましょう。`?_` のところに一意性のゴールが残ります。"
  refine ⟨Real.sqrt 3, ⟨hpos, hsq⟩, ?_⟩
  Hint "一意性のゴールでは、任意の解 `y` とその条件 `hy` を `intro y hy` で受け取ります。"
  intro y hy
  Hint "前問の `positive_square_three_at_most_one` を `apply` すると、`y` が条件を満たす証明と `Real.sqrt 3` が条件を満たす証明が必要です。"
  apply positive_square_three_at_most_one
  exact hy
  constructor
  exact hpos
  exact hsq

NewTheorem positive_square_three_at_most_one

Conclusion "
紙では、3の正の平方根を具体的に挙げて存在を示します。次に、条件を満たす二つの数が一致するという前問の結果を使います。候補を挙げた部分と、どの候補も一致すると示した部分が、それぞれ存在と一意性に対応します。前問では『高々一つ』までしか示していなかった点にも注意しましょう。
"
