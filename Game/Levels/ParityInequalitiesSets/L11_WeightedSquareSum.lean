import Game.Doc.ParityInequalitiesSets

World "ParityInequalitiesSets"
Level 11
Title "重みを変えた和の2乗を比べる"

Introduction "
任意の実数 `x` と `y` について、`(x + 2 * y) ^ 2 ≤ 5 * (x ^ 2 + y ^ 2)` を示します。

第2問のように、まず両辺の差を計算してから使う性質を決めましょう。係数が変わると、差がどんな平方になるかも変わります。
"

/-- `(x + 2 * y) ^ 2` は `5 * (x ^ 2 + y ^ 2)` 以下だと示してください。 -/
Statement (x y : ℝ) : (x + 2 * y) ^ 2 ≤ 5 * (x ^ 2 + y ^ 2) := by
  Hint (hidden := true) "右辺から左辺を引いて展開します。平方にまとめるときは、`x ^ 2` と `y ^ 2` の係数を手がかりにしましょう。"
  have hid : 5 * (x ^ 2 + y ^ 2) - (x + 2 * y) ^ 2 = (2 * x - y) ^ 2 := by ring
  Hint (hidden := true) "等式 `{hid}` と、右辺の平方が0以上だという性質を組み合わせましょう。"
  linarith only [hid, sq_nonneg (2 * x - y)]

Conclusion "両辺の差は `(2x − y)²` に等しく、0以上です。式の形を先に計算すると、どの平方の非負性を使うか決まります。"
