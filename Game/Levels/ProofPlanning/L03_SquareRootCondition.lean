import Game.Doc.ProofPlanning
import Game.Mathlib.RealSqrt

World "ProofPlanning"
Level 3
Title "平方根の定理に必要な条件をそろえる"

Introduction "
### 仮定と定理の条件を比べる
今回のゴールは、正の実数 `a` の平方根を2乗すると `a` に戻ることです。`Real.sq_sqrt` は、`0 ≤ a` が分かれば、この等式を示せる定理です。

手元の `ha : 0 < a` からは、`a` が0より大きいと分かります。`le_of_lt` は、厳密な不等式 `<` から、等しい場合も含む不等式 `≤` を導く定理です。まず定理に渡す `0 ≤ a` を得る方法を考えましょう。正であることは十分ですが、平方根を2乗して元の値に戻すには非負であれば十分です。`a = 0` の場合もこの定理の条件を満たします。

方針を二段階に分けると、① `0 < a` から `0 ≤ a` を得る、② その証明を `Real.sq_sqrt` に渡す、となります。
"

/-- 正の実数 `a` について、`a` の平方根を2乗すると元に戻ることを示してください。 -/
Statement (a : ℝ) (ha : 0 < a) : (Real.sqrt a) ^ 2 = a := by
  Hint "`le_of_lt {ha}` で `0 ≤ {a}` を得られます。その証明を `Real.sq_sqrt` に渡し、`exact Real.sq_sqrt (le_of_lt {ha})` と入力しましょう。"
  exact Real.sq_sqrt (le_of_lt ha)

NewTheorem le_of_lt

Conclusion "手元の仮定から平方根の定理に必要な条件を導き、その定理をゴールに使いました。

### 中間の命題を明示する書き方
標準の名前 a, ha を使うと、同じ方針を次のように二段階で書くこともできます。

```lean
have ha0 : 0 ≤ a := by
  exact le_of_lt ha
exact Real.sq_sqrt ha0
```

最初の `have` は定理に必要な条件を作る行で、最後の `exact` は定理を適用する行です。一行の証明と数学的な内容は同じです。"
