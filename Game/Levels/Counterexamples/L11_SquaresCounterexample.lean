import Game.Doc.Counterexamples

-- Flat Proof: allow one-step auxiliary goals in both Statement and Runner.
set_option linter.oldObtain false

World "Counterexamples"
Level 11
Title "2乗が同じでも元の数は異なる"

Introduction "
### 2乗が等しい二つの数
`¬ (∀ x y : ℝ, x ^ 2 = y ^ 2 → x = y)` は、「2乗が同じ実数は必ず等しい」という主張の否定です。反例には、`x ^ 2 = y ^ 2` が成り立ち、`x = y` が成り立たない二つの実数を選びます。

第6問では、二つの数が0以上だという仮定を使いました。今回は `x` と `y` にどんな実数を選べるか考えてみましょう。
"

/-- 2乗が等しい二つの実数が、必ずしも等しくないことを示してください。 -/
Statement :
    ¬ (∀ x y : ℝ, x ^ 2 = y ^ 2 → x = y) := by
  intro h
  Hint (hidden := true) "正の数と負の数で、0から同じ距離にあるものを考えてみましょう。まず両者の2乗が等しいことを `obtain hsq` で示し、続いて仮定 `h` に適用します。"
  obtain hsq : (1 : ℝ) ^ 2 = (-1 : ℝ) ^ 2
  norm_num
  obtain heq : (1 : ℝ) = -1
  apply h
  exact hsq
  Hint (hidden := true) "`heq` の両辺は具体的な値です。その等式が成り立つかを計算で確かめられます。"
  norm_num at heq

Conclusion "2乗が同じで元の値が異なる組を見つけ、全称命題を否定しました。`x = 1`、`y = -1` の組では `x` が非負なので、`0 ≤ x` だけを仮定に戻しても、同じ組が反例になります。"
