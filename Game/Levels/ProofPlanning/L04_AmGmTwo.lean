import Game.Doc.ProofPlanning
import Game.Levels.ProofPlanning.L04_SqrtMulFromUniqueness

/-- 二つの正の実数の相乗平均は、相加平均以下です。 -/
TheoremDoc am_gm_two as "二つの正の実数の相加平均と相乗平均"

World "ProofPlanning"
Level 5
Title "平方の非負性から相加平均と相乗平均を比べる"

Introduction "
### 二つの平均の差に注目する
正の実数 `a` と `b` に対し、相加平均は `(a + b) / 2`、相乗平均は `Real.sqrt (a * b)` です。ゴールを示すには、相加平均から相乗平均を引いた差が0以上だと分かれば十分です。差の2倍をとると `a + b - 2 * Real.sqrt (a * b)` になります。この式を非負であることが分かる形（例えばある式の平方）に変形できないでしょうか。

第3問と第4問で使った平方根の定理を思い出し、必要な途中の等式を `have` で準備しましょう。方針が立たなければヒントを開きます。最後に自動化を使う場合も、何と何を組み合わせるのかを説明できるようにしましょう。

Typewriter では、複数行の `have ... := by` を一手として入力します。Ctrl+Enter で改行し、`have` の内側の `calc` と各行の計算を順に字下げします。書き終えたら Enter で実行します。
"

/-- 正の実数 `a` と `b` について、相乗平均が相加平均以下であることを示してください。 -/
Statement am_gm_two
    (a b : ℝ)
    (ha : 0 < a) (hb : 0 < b) :
    Real.sqrt (a * b) ≤ (a + b) / 2 := by
  Hint (hidden := true) "平方根の差の平方を利用する方針を考えます。まず前の問題と同じように、`{ha}` から非負性を導いて平方根の定理に渡します。`have hsa : (Real.sqrt {a}) ^ 2 = {a} := Real.sq_sqrt (le_of_lt {ha})` と入力しましょう。"
  have hsa : (Real.sqrt a) ^ 2 = a :=
    Real.sq_sqrt (le_of_lt ha)
  Hint (hidden := true) "`{b}` についても同じ準備をします。`have hsb : (Real.sqrt {b}) ^ 2 = {b} := Real.sq_sqrt (le_of_lt {hb})` と入力しましょう。"
  have hsb : (Real.sqrt b) ^ 2 = b :=
    Real.sq_sqrt (le_of_lt hb)
  Hint (hidden := true) "前問で証明した `sqrt_mul_of_nonneg_custom` に二つの非負条件を渡します。`have hmul : Real.sqrt ({a} * {b}) = Real.sqrt {a} * Real.sqrt {b} := sqrt_mul_of_nonneg_custom {a} {b} (le_of_lt {ha}) (le_of_lt {hb})` と入力しましょう。"
  have hmul :
      Real.sqrt (a * b) =
        Real.sqrt a * Real.sqrt b :=
    sqrt_mul_of_nonneg_custom a b (le_of_lt ha) (le_of_lt hb)
  Hint (hidden := true) "平方根の差を2乗すると0以上です。`have hsq : 0 ≤ (Real.sqrt {a} - Real.sqrt {b}) ^ 2 := sq_nonneg _` と書きましょう。`_` は、直前に指定した命題の形から Lean が補います。"
  have hsq :
      0 ≤ (Real.sqrt a - Real.sqrt b) ^ 2 :=
    sq_nonneg _
  Hint (hidden := true) "平方根の差の2乗を `ring` で展開し、`{hsa}`、`{hsb}` で平方根の平方を元の数に戻し、`← {hmul}` で平方根の積を積の平方根へ置き換えます。`hmul` の等式は積の平方根から平方根の積への向きなので、今回は逆向きに使います。次の `have` 全体をまとめて入力しましょう。

```lean
have hidentity : (Real.sqrt {a} - Real.sqrt {b}) ^ 2 =
    {a} + {b} - 2 * Real.sqrt ({a} * {b}) := by
  calc
    (Real.sqrt {a} - Real.sqrt {b}) ^ 2 =
        (Real.sqrt {a}) ^ 2 + (Real.sqrt {b}) ^ 2 -
        2 * (Real.sqrt {a} * Real.sqrt {b}) := by
          ring
    _ = {a} + {b} - 2 * Real.sqrt ({a} * {b}) := by
          rw [{hsa}, {hsb}, ← {hmul}]
```"
  have hidentity :
      (Real.sqrt a - Real.sqrt b) ^ 2 =
        a + b - 2 * Real.sqrt (a * b) := by
    calc
      (Real.sqrt a - Real.sqrt b) ^ 2 =
          (Real.sqrt a) ^ 2 +
          (Real.sqrt b) ^ 2 -
          2 * (Real.sqrt a * Real.sqrt b) := by
            ring
      _ = a + b - 2 * Real.sqrt (a * b) := by
            rw [hsa, hsb, ← hmul]
  Hint (hidden := true) "`{hsq}` は平方が非負であること、`{hidentity}` はその平方が二つの平均の差の2倍であることを表します。`linarith only [{hsq}, {hidentity}]` で結論を示しましょう。"
  linarith only [hsq, hidentity]

Conclusion "平方根の定理の条件を確かめてから平均の差を平方に結び付け、相乗平均が相加平均以下であることを示しました。

### 数学の式で答え合わせ
(√a−√b)² = a+b−2√(ab) ≥ 0 です。したがって (a+b)/2−√(ab) = (√a−√b)²/2 ≥ 0 となります。`ring` は平方の展開、`rw` は平方根の定理による書き換え、`linarith` は最後の等式と不等式の組合せを担当します。

なぜ平方根の差の平方を選んだのか説明できますか。第11問では、この平方が0になる条件を調べます。"
