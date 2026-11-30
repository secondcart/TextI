import Game.Doc.EquivalenceSets

-- Flat Proof: allow one-step auxiliary goals in both Statement and Runner.
set_option linter.oldObtain false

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
  Hint "反例には `-2` を使えます。まず `obtain hsq : (-2 : ℝ) ^ 2 = 4` と置き、`norm_num` で確かめましょう。"
  obtain hsq : (-2 : ℝ) ^ 2 = 4
  norm_num
  Hint "仮定 `h` を `-2` に適用すると、`-2 = 2` になってしまいます。`obtain hbad : (-2 : ℝ) = 2` と書き、これを証明してみましょう。"
  obtain hbad : (-2 : ℝ) = 2
  Hint "`apply h` で、もとの含意を使います。残るゴールは `(-2) ^ 2 = 4` です。"
  apply h
  Hint "今示した `hsq` を使いましょう。"
  exact hsq
  Hint "`hbad` は `-2 = 2` という偽の等式です。`norm_num at hbad` で矛盾を確かめましょう。"
  norm_num at hbad

Conclusion "x = −2 の場合も x² = 4 が成り立ちます。しかし x = 2 は成り立ちません。これが逆向きの含意の反例です。`obtain` で反例の性質を証明してから `apply h` で仮定を使うと、何を根拠に矛盾したのかが一行ずつ分かります。"
