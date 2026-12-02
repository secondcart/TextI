import Game.Doc.ProofPlanning
import Game.Levels.ProofPlanning


World "ReadingMathematics"
Level 4
Title "正の仮定を非負まで弱める"

Introduction "
### 証明で実際に使う条件を読み直す
第12回の証明では、正であるという仮定 `0 < a` と `0 < b` から、非負であることを表す `0 ≤ a` と `0 ≤ b` を導きました。今回は最初から非負だけを仮定して、同じ不等式を証明します。これで `a` や `b` が0の場合も扱えます。

`Real.sq_sqrt` は、平方根を取る数が非負であれば使えます。第12回で示した `sqrt_mul_of_nonneg_custom` も、二つの因子が非負であれば使えます。どちらの仮定をどこで使うか考えましょう。

第12回で考えた平方根の差の平方を思い出し、その展開から二つの平均を比べる式を自分で作ってみましょう。途中で止まったらヒントを順に確認してください。
"

/-- 非負の実数 `a` と `b` について、相乗平均が相加平均以下であることを示してください。 -/
Statement (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a * b) ≤ (a + b) / 2 := by
  Hint (strict := true) "`{ha}` は `Real.sq_sqrt` が求める条件そのものです。`have hsa : (Real.sqrt {a}) ^ 2 = {a} := Real.sq_sqrt {ha}` と書き、`{a}` の平方根を2乗すると元に戻ることを示しましょう。"
  have hsa : (Real.sqrt a) ^ 2 = a := Real.sq_sqrt ha
  Hint (strict := true) "`{b}` については `{hb}` を渡せます。`have hsb : (Real.sqrt {b}) ^ 2 = {b} := Real.sq_sqrt {hb}` と書きましょう。"
  have hsb : (Real.sqrt b) ^ 2 = b := Real.sq_sqrt hb
  Hint (strict := true) "積の平方根の補題に `{ha}` と `{hb}` を渡します。`have hmul : Real.sqrt ({a} * {b}) = Real.sqrt {a} * Real.sqrt {b} := sqrt_mul_of_nonneg_custom {a} {b} {ha} {hb}` と書きましょう。"
  have hmul : Real.sqrt (a * b) = Real.sqrt a * Real.sqrt b := sqrt_mul_of_nonneg_custom a b ha hb
  Hint (strict := true) "実数の平方は0以上です。`have hsq : 0 ≤ (Real.sqrt {a} - Real.sqrt {b}) ^ 2 := sq_nonneg _` で、平方根の差を2乗した式が0以上であることを示しましょう。"
  have hsq : 0 ≤ (Real.sqrt a - Real.sqrt b) ^ 2 := sq_nonneg _
  Hint (hidden := true) (strict := true) "平方根の差の平方を展開すると、二つの平方と積が現れます。既に得た三つの等式を使って、`{a} + {b} - 2 * Real.sqrt ({a} * {b})` の形を目指しましょう。補助命題は証明と一緒に入力します。`have hexpand : (Real.sqrt {a} - Real.sqrt {b}) ^ 2 = (Real.sqrt {a}) ^ 2 + (Real.sqrt {b}) ^ 2 - 2 * (Real.sqrt {a} * Real.sqrt {b}) := by ring` と書きましょう。完了すると名前の付いた事実を元のゴールで利用できます。"
  have hexpand : (Real.sqrt a - Real.sqrt b) ^ 2 = (Real.sqrt a) ^ 2 + (Real.sqrt b) ^ 2 - 2 * (Real.sqrt a * Real.sqrt b) := by ring
  Hint (hidden := true) (strict := true) "補助命題は証明と一緒に入力します。`have hid : (Real.sqrt {a} - Real.sqrt {b}) ^ 2 = {a} + {b} - 2 * Real.sqrt ({a} * {b}) := by rw [{hexpand}]; rw [{hsa}, {hsb}, ← {hmul}]` と書きましょう。完了すると名前の付いた事実を元のゴールで利用できます。"
  have hid : (Real.sqrt a - Real.sqrt b) ^ 2 = a + b - 2 * Real.sqrt (a * b) := by rw [hexpand]; rw [hsa, hsb, ← hmul]
  Hint "差の符号を `linarith only [{hsq}, {hid}]` で求め、不等式を示しましょう。"
  linarith only [hsq, hid]

Conclusion "平方根の定理が求める条件を一つずつ確かめ、0も含む非負の実数について不等式を示しました。

### 仮定の使用箇所を振り返る
- `Real.sq_sqrt ha`：`0 ≤ a` を使う。
- `Real.sq_sqrt hb`：`0 ≤ b` を使う。
- `sqrt_mul_of_nonneg_custom a b ha hb`：二つの非負条件を使う。
- `sq_nonneg`：任意の実数の平方について使えるので、追加の符号条件は不要。
- `ring`：多項式の等式を整理するので、追加の符号条件は不要。
- `linarith`：得られた等式と不等式から結論を導くので、追加の符号条件は不要。

この証明では厳密な正値性を使わないため、正から非負へ仮定を弱められます。これは証明した範囲が広がったという意味であり、この範囲外では必ず不等式が不成立になるという意味ではありません。"
