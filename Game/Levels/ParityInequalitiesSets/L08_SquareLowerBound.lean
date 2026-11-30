import Game.Doc.ParityInequalitiesSets

-- Flat Proof: allow one-step auxiliary goals in both Statement and Runner.
set_option linter.oldObtain false

World "ParityInequalitiesSets"
Level 9
Title "実数の2乗に1を足すと、その実数の2倍以上になる"

Introduction "
### 二つの式の大小を比べる
`x ^ 2 + 1 ≥ 2 * x` は、`x` の2乗に1を足した値が、`x` の2倍以上になるという主張です。記号 `≥` には、両方の値が等しい場合も含まれます。この主張はすべての実数 `x` について示す必要があります。

第2問では、ある式の2乗が0以上であることを使って不等式を示しました。今回の二つの式を比べるとき、どの式の2乗を使えるでしょうか。 第2問で紹介した `nlinarith` を使う方法もあります。どちらの方法でも、まず使う平方を自分で見つけることが大切です。
"

/-- どの実数 `x` についても、`x ^ 2 + 1` が `2 * x` 以上になることを示してください。 -/
Statement (x : ℝ) : x ^ 2 + 1 ≥ 2 * x := by
  Hint (hidden := true) "左辺から右辺を引いた式を考えてみましょう。どんな式の2乗にまとめられるでしょうか。第2問の `ring` と `linarith only` を組み合わせる方法でも、`nlinarith` に平方の非負性を渡す方法でも構いません。"
  obtain hid : x ^ 2 + 1 - 2 * x = (x - 1) ^ 2
  ring
  Hint (hidden := true) "差の値を表す `{hid}` と、平方が0以上であるという事実を組み合わせましょう。"
  linarith only [hid, sq_nonneg (x - 1)]

Conclusion "
目的は `x² + 1 ≥ 2x` を示すことです。両辺の差を調べる方針を立て、`x² + 1 − 2x = (x − 1)²` を計算しました。その平方が0以上なので、もとの不等式が成り立ちます。さらに、等号が成り立つのは `(x − 1)² = 0`、つまり `x = 1` の場合です。

### 別解：`nlinarith` を使う
同じ命題は、`nlinarith [sq_nonneg (x - 1)]` でも証明できます。`sq_nonneg (x - 1)` が平方の非負性を伝え、`nlinarith` が展開と整理を行います。大切なのは、どの平方の非負性を使えばよいかを考えることです。
"
