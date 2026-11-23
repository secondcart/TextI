import Game.Doc.ProofPlanning
import Game.Levels.ProofPlanning.L04_SqrtMulFromUniqueness

World "ReadingMathematics"
Level 4
Title "正の仮定を非負まで弱める"

Introduction "
### 証明で実際に使う条件を読み直す
第12回の証明では、正であるという仮定 `0 < a` と `0 < b` から、非負であることを表す `0 ≤ a` と `0 ≤ b` を導きました。今回は最初から非負だけを仮定して、同じ不等式を証明します。これで `a` や `b` が0の場合も扱えます。

`Real.sq_sqrt` は、平方根を取る数が非負であれば使えます。第12回で示した積の平方根の補題も、二つの因子が非負であれば使えます。各定理を使う箇所で、どちらの仮定が役立つか確かめてみましょう。
"

/-- 非負の実数 `a` と `b` について、相乗平均が相加平均以下であることを示してください。 -/
Statement (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a * b) ≤ (a + b) / 2 := by
  Hint "`{ha}` は `Real.sq_sqrt` が求める条件そのものです。`have hsa : (Real.sqrt {a}) ^ 2 = {a} := Real.sq_sqrt {ha}` と書き、`{a}` の平方根を2乗すると元に戻ることを示しましょう。"
  have hsa : (Real.sqrt a) ^ 2 = a := Real.sq_sqrt ha
  Hint "`{b}` については `{hb}` を渡せます。`have hsb : (Real.sqrt {b}) ^ 2 = {b} := Real.sq_sqrt {hb}` と書きましょう。"
  have hsb : (Real.sqrt b) ^ 2 = b := Real.sq_sqrt hb
  Hint "積の平方根の補題に `{ha}` と `{hb}` を渡します。`have hmul : Real.sqrt ({a} * {b}) = Real.sqrt {a} * Real.sqrt {b} := sqrt_mul_of_nonneg_custom {a} {b} {ha} {hb}` と書きましょう。"
  have hmul : Real.sqrt (a * b) = Real.sqrt a * Real.sqrt b := sqrt_mul_of_nonneg_custom a b ha hb
  Hint "実数の平方は0以上です。`have hsq : 0 ≤ (Real.sqrt {a} - Real.sqrt {b}) ^ 2 := sq_nonneg _` で、平方根の差を2乗した式が0以上であることを示しましょう。"
  have hsq : 0 ≤ (Real.sqrt a - Real.sqrt b) ^ 2 := sq_nonneg _
  Hint "平方を `ring` で展開してから、平方根についての三つの等式で書き換えましょう。二つの平均の差につながる次の等式を、Ctrl+Enter でまとめて入力します。

```lean
have hid : (Real.sqrt {a} - Real.sqrt {b}) ^ 2 =
    {a} + {b} - 2 * Real.sqrt ({a} * {b}) := by
  calc
    (Real.sqrt {a} - Real.sqrt {b}) ^ 2 =
        (Real.sqrt {a}) ^ 2 + (Real.sqrt {b}) ^ 2 -
          2 * (Real.sqrt {a} * Real.sqrt {b}) := by ring
    _ = {a} + {b} - 2 * Real.sqrt ({a} * {b}) := by rw [{hsa}, {hsb}, {hmul}]
```"
  have hid : (Real.sqrt a - Real.sqrt b) ^ 2 =
      a + b - 2 * Real.sqrt (a * b) := by
    calc
      (Real.sqrt a - Real.sqrt b) ^ 2 =
          (Real.sqrt a) ^ 2 + (Real.sqrt b) ^ 2 -
            2 * (Real.sqrt a * Real.sqrt b) := by ring
      _ = a + b - 2 * Real.sqrt (a * b) := by rw [hsa, hsb, hmul]
  Hint "差の符号を `linarith only [{hsq}, {hid}]` で求め、不等式を示しましょう。"
  linarith only [hsq, hid]

Conclusion "平方根の定理が求める条件を一つずつ確かめ、0も含む非負の実数について不等式を示しました。"
