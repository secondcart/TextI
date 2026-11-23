import Game.Doc.ProofPlanning
import Game.Levels.ProofPlanning.L04_SqrtMulFromUniqueness

World "ProofPlanning"
Level 11
Title "二つの平均が等しくなる条件を示す"

Introduction "
### 発展練習　不等式の等号成立条件
正の実数 `a` と `b` について、相加平均 `(a + b) / 2` と相乗平均 `Real.sqrt (a * b)` が等しいことと、`a = b` であることが同値だと示しましょう。

第5問では、二つの平均の差を平方根の差の2乗と関連付けました。今回は平均の差が0のとき、その関係からどんな等式が得られるか考えましょう。逆の向きでは、`a = b` の仮定を使って両方の平均を簡単な形に整理します。
"

/-- 二つの平均が等しくなる条件が `a = b` であることを示してください。 -/
Statement (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (a + b) / 2 = Real.sqrt (a * b) ↔ a = b := by
  Hint (hidden := true) "第5問で使った平方根の2乗と積の関係を整理しましょう。平均が等しいという仮定を加えると、平方根の差の2乗はどんな値になりますか。"
  have hsa : (Real.sqrt a) ^ 2 = a := Real.sq_sqrt (le_of_lt ha)
  have hsb : (Real.sqrt b) ^ 2 = b := Real.sq_sqrt (le_of_lt hb)
  have hmul : Real.sqrt (a * b) = Real.sqrt a * Real.sqrt b :=
    sqrt_mul_of_nonneg_custom a b (le_of_lt ha) (le_of_lt hb)
  constructor
  · intro hmean
    Hint (hidden := true) "平均が等しいことから、平方根の差の2乗が0だと示せます。平方を同じ数どうしの積と見て、積が0になる条件を使いましょう。"
    have hzero : (Real.sqrt a - Real.sqrt b) ^ 2 = 0 := by
      nlinarith only [hsa, hsb, hmul, hmean]
    have hprod : (Real.sqrt a - Real.sqrt b) * (Real.sqrt a - Real.sqrt b) = 0 := by
      rw [← pow_two]
      exact hzero
    have hdiff : Real.sqrt a - Real.sqrt b = 0 := by
      rcases mul_eq_zero.mp hprod with hleft | hright
      · exact hleft
      · exact hright
    have hsqrt : Real.sqrt a = Real.sqrt b := sub_eq_zero.mp hdiff
    rw [hsqrt] at hsa
    linarith only [hsa, hsb]
  · intro hab
    Hint (hidden := true) "`a = b` を使うと、相乗平均に現れる積を同じ数どうしの掛け算にできます。準備した平方根の等式も、同じ文字を使った形に書き換えてみましょう。"
    rw [hab] at hmul
    rw [hab]
    nlinarith only [hmul, hsb]

Conclusion "平均が等しいときは平方根の差が0になり、元の数も等しくなります。元の数が等しい場合には、両方の平均が同じ値になることも示しました。"
