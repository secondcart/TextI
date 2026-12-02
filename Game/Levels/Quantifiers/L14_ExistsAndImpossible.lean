import Game.Doc.Quantifiers


World "Quantifiers"
Level 14
Title "存在する数に二つの条件を課した場合"

Introduction "
`∃ y : ℝ, y > 0 ∧ y ^ 2 = -1` は「正であり、かつ2乗が−1である実数がある」という主張です。今度は、選ぶ実数が二つの条件を両方満たす必要があります。

今回は**そのような実数が存在しない**ことを示します。第13問は `→` だったので前提が偽でも成り立ちましたが、今回は `∧` なので両方の条件が必要です。

実数の2乗は常に0以上です。`sq_nonneg y` を使えば `0 ≤ y ^ 2` の証明が得られます。`have hsq : 0 ≤ y ^ 2 := by exact sq_nonneg y` でその事実を補助命題にすれば、`linarith` で `y ^ 2 = -1` と矛盾することを示せます。
"

/-- 正で2乗が−1になる実数が存在しないことを示してください。 -/
Statement : ¬ (∃ y : ℝ, y > 0 ∧ y ^ 2 = -1) := by
  Hint (hidden := true) "存在を仮定し、その実数と二つの条件を取り出しましょう。平方は0以上です。"
  intro h
  rcases h with ⟨y, hy, hs⟩
  Hint (hidden := true) (strict := true) "第1問で使った定理 `sq_nonneg {y}` から `0 ≤ {y} ^ 2` を得られます。補助命題 `hsq` として証明しましょう。補助命題は証明と一緒に入力します。`have hsq : 0 ≤ {y} ^ 2 := by exact sq_nonneg {y}` と書きましょう。完了すると名前の付いた事実を元のゴールで利用できます。"
  have hsq : 0 ≤ y ^ 2 := by exact sq_nonneg y
  Hint (hidden := true) "`{hsq} : 0 ≤ {y} ^ 2` と `{hs} : {y} ^ 2 = -1` は両立しません。`linarith` で矛盾を示しましょう。"
  linarith

Conclusion "どんな実数の平方も0以上なので、平方が−1になる実数は存在しません。第13問の `∃ y, P y → Q y` と今回の `∃ y, P y ∧ Q y` は、**同じ条件を使っていてもまったく違う命題**です。"
