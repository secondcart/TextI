import Game.Doc.ParityInequalitiesSets

World "ParityInequalitiesSets"
Level 12
Title "和の2乗の上界を反例で調べる"

Introduction "
`(x + y) ^ 2 ≤ x ^ 2 + y ^ 2` がすべての実数 `x` と `y` について成り立つ、という主張を否定します。第2問の不等式では、右辺に2を掛けていました。

二つの数を選び、和の2乗が右辺より大きくなる例を探しましょう。一組でも見つかれば、全称命題を否定できます。
"

/-- `(x + y) ^ 2 ≤ x ^ 2 + y ^ 2` を満たさない実数の組を使い、全称命題を否定してください。 -/
Statement : ¬ (∀ x y : ℝ, (x + y) ^ 2 ≤ x ^ 2 + y ^ 2) := by
  Hint (hidden := true) "左辺を展開したときだけ現れる項を見て、それが正になる数を選びましょう。"
  intro h
  have hbad := h 1 1
  Hint (hidden := true) "選んだ数を入れると、`{hbad}` は両辺を計算できる不等式になります。"
  norm_num at hbad

Conclusion "`x = y = 1` のとき、左辺は4、右辺は2です。全称命題は、この一組でも成り立たないため偽です。"
