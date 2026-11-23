import Game.Doc.ContrapositionParity

World "ContrapositionParity"
Level 9
Title "2乗すると値が変わる実数は0でも1でもない"

Introduction "
### 結論が成り立たない場合を考える
`x ^ 2 ≠ x` は、`x` を2乗すると元の値と異なるという仮定です。結論の `x ≠ 0 ∧ x ≠ 1` は、`x` が0と異なり、かつ1とも異なるという意味です。

第6問で使った対偶法を思い出しましょう。この結論が成り立たないと仮定すると、`x` の値について、どのような場合が考えられるでしょうか。
"

/-- 実数 `x` の2乗が `x` と異なるなら、`x` は0とも1とも異なることを示してください。 -/
Statement (x : ℝ) :
    x ^ 2 ≠ x → x ≠ 0 ∧ x ≠ 1 := by
  contrapose! +distrib
  intro h
  Hint (hidden := true) "仮定 `{h}` の『または』を二つの場合に分けて考えましょう。それぞれの値を2乗すると、元の値とどんな関係になりますか。"
  rcases h with hzero | hone
  · nlinarith
  · nlinarith

Conclusion "結論が成り立たない二つの場合を調べ、どちらも2乗して値が変わるという仮定と両立しないことを示しました。"
