import Game.Doc.ProofPlanning
import Game.Mathlib.RealSqrt

/-- `Real.sqrt_one` は、実数の1の平方根が1であることを示します。 -/
TheoremDoc Real.sqrt_one as "1の平方根"

World "ReadingMathematics"
Level 3
Title "符号の仮定を外したときの反例を確かめる"

Introduction "
### 定理を読むときは仮定の働きを調べる
第12回では、二つの実数 `a` と `b` がともに正だと仮定して、相乗平均 `Real.sqrt (a * b)` が相加平均 `(a + b) / 2` 以下であることを証明しました。まず両方の仮定を外すとどうなるか調べます。

`a` と `b` の両方を `-1` にすると、相加平均は `-1`、積の平方根は `1` です。ゴールの先頭にある `¬` は、この値を代入した不等式が成り立たないことを示す記号です。一組でも成り立たない値があれば、すべての実数で不等式が成り立つという主張への反例になります。
"

/-- 二つの値をともに `-1` にすると、相加平均が積の平方根以上になるという主張が成り立たないことを示してください。 -/
Statement :
    ¬ (((-1 : ℝ) + (-1)) / 2 ≥ Real.sqrt ((-1 : ℝ) * (-1))) := by
  Hint "平方根の中身を先に計算します。`have hprod : (-1 : ℝ) * (-1) = 1 := by norm_num` と入力しましょう。`(-1 : ℝ)` は負の1を実数として扱うという指定です。"
  have hprod : (-1 : ℝ) * (-1) = 1 := by norm_num
  Hint "`{hprod}` で平方根の中身を `1` に書き換え、`Real.sqrt_one` で平方根を `1` に書き換えます。二つを順に使うには `rw [{hprod}, Real.sqrt_one]` と入力します。"
  rw [hprod, Real.sqrt_one]
  Hint "残った不等式の両辺は数値だけで計算できます。`norm_num` で、左辺は `-1` なので `1` 以上にはならないことを確かめましょう。"
  norm_num

NewTheorem Real.sqrt_one

Conclusion "符号に条件を課さない主張が偽になることを、具体的な二つの値で確かめました。"
