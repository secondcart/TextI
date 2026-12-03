import Game.Doc.ProofPlanning
import Game.Levels.ProofPlanning.L04_SqrtMulFromUniqueness


/--
**Leanでの定理名：** `am_gm_two`

### 数学的な意味

二つの正の実数の相乗平均は、相加平均以下です。

### 使用例

実数 a, b に対しゴールが `Real.sqrt (a * b) ≤ (a + b) / 2` のとき、次のように書けます。

```lean
apply am_gm_two
```

`0 < a` と `0 < b` を示します。

変数や仮定の名前は例です。実際のゴールに合わせて読み替えてください。
-/
TheoremDoc am_gm_two as "二つの正の実数の相加平均と相乗平均（am_gm_two）"

World "ProofPlanning"
Level 5
Title "平方の非負性から相加平均と相乗平均を比べる"

Introduction "
### 二つの平均の差に注目する
正の実数 `a` と `b` に対し、相加平均は `(a + b) / 2`、相乗平均は `Real.sqrt (a * b)` です。ゴールを示すには、相加平均から相乗平均を引いた差が0以上だと分かれば十分です。差の2倍をとると `a + b - 2 * Real.sqrt (a * b)` になります。この式を非負であることが分かる形（例えばある式の平方）に変形できないでしょうか。

第3問と第4問で使った平方根の定理を思い出し、必要な途中の等式を `have` で準備しましょう。方針が立たなければヒントを開きます。最後に自動化を使う場合も、何と何を組み合わせるのかを説明できるようにしましょう。

Typewriter では短い補助命題を `have h : P := by タクティク` と1行で証明します。補助命題が増えることを確認し、途中式は必要に応じて別々の事実として用意しましょう。
"

/-- 正の実数 `a` と `b` について、相乗平均が相加平均以下であることを示してください。 -/
Statement am_gm_two
    (a b : ℝ)
    (ha : 0 < a) (hb : 0 < b) :
    Real.sqrt (a * b) ≤ (a + b) / 2 := by
  Hint (hidden := true) (strict := true) "平方根の差の平方を利用する方針を考えます。まず前の問題と同じように、`{ha}` から非負性を導いて平方根の定理に渡します。`have hsa : (Real.sqrt {a}) ^ 2 = {a} := Real.sq_sqrt (le_of_lt {ha})` と入力しましょう。"
  have hsa : (Real.sqrt a) ^ 2 = a := Real.sq_sqrt (le_of_lt ha)
  Hint (hidden := true) (strict := true) "`{b}` についても同じ準備をします。`have hsb : (Real.sqrt {b}) ^ 2 = {b} := Real.sq_sqrt (le_of_lt {hb})` と入力しましょう。"
  have hsb : (Real.sqrt b) ^ 2 = b := Real.sq_sqrt (le_of_lt hb)
  Hint (hidden := true) (strict := true) "前問で証明した `sqrt_mul_of_nonneg_custom` に二つの非負条件を渡します。`have hmul : Real.sqrt ({a} * {b}) = Real.sqrt {a} * Real.sqrt {b} := sqrt_mul_of_nonneg_custom {a} {b} (le_of_lt {ha}) (le_of_lt {hb})` と入力しましょう。"
  have hmul : Real.sqrt (a * b) = Real.sqrt a * Real.sqrt b := sqrt_mul_of_nonneg_custom a b (le_of_lt ha) (le_of_lt hb)
  Hint (hidden := true) (strict := true) "平方根の差を2乗すると0以上です。`have hsq : 0 ≤ (Real.sqrt {a} - Real.sqrt {b}) ^ 2 := sq_nonneg _` と書きましょう。`_` は、直前に指定した命題の形から Lean が補います。"
  have hsq : 0 ≤ (Real.sqrt a - Real.sqrt b) ^ 2 := sq_nonneg _
  Hint (hidden := true) (strict := true) "補助命題は証明と一緒に入力します。`have hexpand : (Real.sqrt {a} - Real.sqrt {b}) ^ 2 = (Real.sqrt {a}) ^ 2 + (Real.sqrt {b}) ^ 2 - 2 * (Real.sqrt {a} * Real.sqrt {b}) := by ring` と書きましょう。完了すると名前の付いた事実を元のゴールで利用できます。"
  have hexpand : (Real.sqrt a - Real.sqrt b) ^ 2 = (Real.sqrt a) ^ 2 + (Real.sqrt b) ^ 2 - 2 * (Real.sqrt a * Real.sqrt b) := by ring
  Hint (hidden := true) (strict := true) "補助命題は証明と一緒に入力します。`have hidentity : (Real.sqrt {a} - Real.sqrt {b}) ^ 2 = {a} + {b} - 2 * Real.sqrt ({a} * {b}) := by rw [{hexpand}]; rw [{hsa}, {hsb}, ← {hmul}]` と書きましょう。完了すると名前の付いた事実を元のゴールで利用できます。"
  have hidentity : (Real.sqrt a - Real.sqrt b) ^ 2 = a + b - 2 * Real.sqrt (a * b) := by rw [hexpand]; rw [hsa, hsb, ← hmul]
  Hint (hidden := true) "`{hsq}` は平方が非負であること、`{hidentity}` はその平方が二つの平均の差の2倍であることを表します。`linarith only [{hsq}, {hidentity}]` で結論を示しましょう。"
  linarith only [hsq, hidentity]

Conclusion "平方根の定理の条件を確かめてから平均の差を平方に結び付け、相乗平均が相加平均以下であることを示しました。

### 数学の式で答え合わせ
(√a−√b)² = a+b−2√(ab) ≥ 0 です。したがって (a+b)/2−√(ab) = (√a−√b)²/2 ≥ 0 となります。`ring` は平方の展開、`rw` は平方根の定理による書き換え、`linarith` は最後の等式と不等式の組合せを担当します。

なぜ平方根の差の平方を選んだのか説明できますか。第11問では、この平方が0になる条件を調べます。"
