import Game.Doc.ContrapositionParity

World "ContrapositionParity"
Level 9
Title "2乗すると値が変わる実数は0でも1でもない"

Introduction "
### 結論が成り立たない場合を考える
`x ^ 2 ≠ x` は、`x` を2乗すると元の値と異なるという仮定です。結論の `x ≠ 0 ∧ x ≠ 1` は、`x` が0と異なり、かつ1とも異なるという意味です。

第6問で使った対偶法を思い出しましょう。今回は `contrapose! +distrib` というタクティクも使えます。`contrapose` と同じく対偶を取り、さらに否定を内側へ移して、`¬ (x ≠ 0 ∧ x ≠ 1)` を「`x = 0` または `x = 1`」として扱いやすくします。

証明したい命題をいきなり計算で解決するのではなく、結論が成り立たない場合を具体的に調べてみましょう。
"

/-- 実数 `x` の2乗が `x` と異なるなら、`x` は0とも1とも異なることを示してください。 -/
Statement (x : ℝ) :
    x ^ 2 ≠ x → x ≠ 0 ∧ x ≠ 1 := by
  Hint (hidden := true) "まず対偶を考えましょう。`contrapose! +distrib` は対偶を取るとともに、否定を等式や論理積の内側に移すタクティクです。"
  contrapose! +distrib
  Hint (hidden := true) "対偶の仮定として、`x = 0 ∨ x = 1` を受け取ります。`intro h` を使いましょう。"
  intro h
  Hint (hidden := true) "仮定 `{h}` の『または』を二つの場合に分けて考えましょう。それぞれの値を2乗すると、元の値とどんな関係になりますか。"
  rcases h with hzero | hone
  · nlinarith
  · nlinarith

NewTactic «contrapose!»

Conclusion "`contrapose! +distrib` で、`x = 0` または `x = 1` という二つの場合に帰着しました。どちらの場合も `x ^ 2 = x` なので、元の仮定 `x ^ 2 ≠ x` に反します。`contrapose` との違いは、否定の整理まで同時に行う点です。"
