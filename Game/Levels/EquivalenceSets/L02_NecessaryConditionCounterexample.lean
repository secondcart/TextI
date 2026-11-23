import Game.Doc.EquivalenceSets

World "EquivalenceSets"
Level 2
Title "十分条件が必要条件にもなるか調べる"

Introduction "
前の問題では、`x = 2` が `x ^ 2 = 4` の十分条件であることを示しました。`x = 2` が必要条件でもあるとすれば、`x ^ 2 = 4` のときはいつも `x = 2` が成り立つはずです。

この問題では、向きを入れ替えた含意に反例を作ります。2乗が4になる別の数を考えましょう。
"

/-- `x = 2` が `x ^ 2 = 4` の必要条件ではないことを示してください。 -/
Statement : ¬ (∀ x : ℝ, x ^ 2 = 4 → x = 2) := by
  Hint "すべての実数で含意が成り立つと仮定し、`intro h` で受け取りましょう。"
  intro h
  Hint "－2の2乗も4です。`have hbad := {h} (-2) (by norm_num)` と書いて、この数に仮定を使いましょう。"
  have hbad := h (-2) (by norm_num)
  Hint "新しい仮定 `{hbad}` では、－2が2に等しいことになっています。`norm_num at {hbad}` で矛盾を確かめましょう。"
  norm_num at hbad

Conclusion "x = −2 の場合も x² = 4 が成り立ちます。この反例で、元の含意を逆にすると偽になることを確かめました。"
