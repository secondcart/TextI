import Game.Doc.ProofPlanning
import Game.Levels.ProofPlanning.L04_SqrtMulFromUniqueness

/-- 二つの正の実数の相乗平均は、相加平均以下です。 -/
TheoremDoc am_gm_two as "二つの正の実数の相加平均と相乗平均"

World "ProofPlanning"
Level 5
Title "平方の非負性から相加平均と相乗平均を比べる"

Introduction "
### 二つの平均の差に注目する
正の実数 `a` と `b` に対し、相加平均は `(a + b) / 2`、相乗平均は `Real.sqrt (a * b)` です。ゴールを示すには、相加平均から相乗平均を引いた差が0以上だと分かれば十分です。この差の2倍は、平方根の差を2乗した `(Real.sqrt a - Real.sqrt b) ^ 2` に等しくなります。

平方根の差の2乗を展開すると、各平方根の2乗と二つの平方根の積が現れます。まずそれぞれを元の数や積の平方根に置き換える定理を確認し、`have` で途中の等式に名前を付けましょう。最後に平方が0以上であることを使います。

Typewriter では、複数行の `have ... := by` を一手として入力します。Ctrl+Enter で改行し、`have` の内側の `calc` と各行の計算を順に字下げします。書き終えたら Enter で実行します。
"

/-- 正の実数 `a` と `b` について、相乗平均が相加平均以下であることを示してください。 -/
Statement am_gm_two
    (a b : ℝ)
    (ha : 0 < a) (hb : 0 < b) :
    Real.sqrt (a * b) ≤ (a + b) / 2 := by
  Hint "前の問題と同じように、`{ha}` から非負性を導いて平方根の定理に渡します。`have hsa : (Real.sqrt {a}) ^ 2 = {a} := Real.sq_sqrt (le_of_lt {ha})` と入力しましょう。"
  have hsa : (Real.sqrt a) ^ 2 = a :=
    Real.sq_sqrt (le_of_lt ha)
  Hint "`{b}` についても同じ準備をします。`have hsb : (Real.sqrt {b}) ^ 2 = {b} := Real.sq_sqrt (le_of_lt {hb})` と入力しましょう。"
  have hsb : (Real.sqrt b) ^ 2 = b :=
    Real.sq_sqrt (le_of_lt hb)
  Hint "前問で証明した `sqrt_mul_of_nonneg_custom` に二つの非負条件を渡します。`have hmul : Real.sqrt ({a} * {b}) = Real.sqrt {a} * Real.sqrt {b} := sqrt_mul_of_nonneg_custom {a} {b} (le_of_lt {ha}) (le_of_lt {hb})` と入力しましょう。"
  have hmul :
      Real.sqrt (a * b) =
        Real.sqrt a * Real.sqrt b :=
    sqrt_mul_of_nonneg_custom a b (le_of_lt ha) (le_of_lt hb)
  Hint "平方根の差を2乗すると0以上です。`have hsq : 0 ≤ (Real.sqrt {a} - Real.sqrt {b}) ^ 2 := sq_nonneg _` と書きましょう。`_` は、直前に指定した命題の形から Lean が補います。"
  have hsq :
      0 ≤ (Real.sqrt a - Real.sqrt b) ^ 2 :=
    sq_nonneg _
  Hint "平方根の差の2乗を `ring` で展開し、`{hsa}`、`{hsb}`、`{hmul}` で書き換えます。次の `have` 全体をまとめて入力しましょう。

```lean
have hidentity : (Real.sqrt {a} - Real.sqrt {b}) ^ 2 =
    {a} + {b} - 2 * Real.sqrt ({a} * {b}) := by
  calc
    (Real.sqrt {a} - Real.sqrt {b}) ^ 2 =
        (Real.sqrt {a}) ^ 2 + (Real.sqrt {b}) ^ 2 -
        2 * (Real.sqrt {a} * Real.sqrt {b}) := by
          ring
    _ = {a} + {b} - 2 * Real.sqrt ({a} * {b}) := by
          rw [{hsa}, {hsb}, {hmul}]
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
            rw [hsa, hsb, hmul]
  Hint "`{hsq}` は平方が非負であること、`{hidentity}` はその平方が二つの平均の差の2倍であることを表します。`linarith only [{hsq}, {hidentity}]` で結論を示しましょう。"
  linarith only [hsq, hidentity]

Conclusion "平方根の定理の条件を確かめてから平均の差を平方に結び付け、相乗平均が相加平均以下であることを示しました。"
