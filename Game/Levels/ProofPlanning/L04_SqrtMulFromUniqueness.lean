import Game.Doc.ProofPlanning
import Game.Mathlib.RealSqrt
import Game.Levels.Counterexamples

/-- `Real.sqrt_nonneg x` は、Lean の平方根が0以上であることを示します。 -/
TheoremDoc Real.sqrt_nonneg as "実数の平方根は非負"

/-- `mul_nonneg ha hb` は、二つの非負な実数の積が非負であることを示します。 -/
TheoremDoc mul_nonneg as "非負な数の積は非負"

/-- `mul_pow` で積のべき乗を、それぞれのべき乗の積に書き換えられます。 -/
TheoremDoc mul_pow as "積のべき乗"

/-- `a` と `b` が非負なら、積の平方根は平方根の積に等しくなります。 -/
TheoremDoc sqrt_mul_of_nonneg_custom as "非負の実数の積の平方根"

World "ProofPlanning"
Level 4
Title "平方根の積の公式を一意性から示す"

Introduction "
### 非負の平方根は一つに決まる
積の平方根と、二つの平方根の積を比べます。どちらも非負で、どちらを2乗しても元の積 `a * b` に戻るなら、両方は同じ数です。この方針で使う条件を一つずつ確認しましょう。

前に学んだ非負の実数の平方の一意性 `nonneg_eq_of_sq_eq_custom` を利用します。左辺を u、右辺を v とみると、この定理には u≥0、v≥0、u²=v² の三つの証明が必要です。`apply` は結論 u=v を現在のゴールに合わせ、まだ証明していない三条件をゴールとして残します。

非負という条件を忘れてはいけません。例えば 2²=(−2)² ですが、2 と −2 は等しくありません。
"

/-- 非負な実数の積の平方根が、平方根の積に等しいと示してください。 -/
Statement sqrt_mul_of_nonneg_custom (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a * b) = Real.sqrt a * Real.sqrt b := by
  Hint "`apply nonneg_eq_of_sq_eq_custom` で、両方の非負性と平方の等号という三つのゴールに分けます。"
  apply nonneg_eq_of_sq_eq_custom
  · Hint "左辺は平方根です。`exact Real.sqrt_nonneg ({a} * {b})` で0以上と示します。"
    exact Real.sqrt_nonneg (a * b)
  · Hint "右辺は二つの平方根の積です。`exact mul_nonneg (Real.sqrt_nonneg {a}) (Real.sqrt_nonneg {b})` で示しましょう。"
    exact mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)
  · Hint "左辺は `Real.sq_sqrt` で積に戻り、右辺は `mul_pow` で平方を二つに分けられます。`rw [Real.sq_sqrt (mul_nonneg {ha} {hb}), mul_pow, Real.sq_sqrt {ha}, Real.sq_sqrt {hb}]` と入力しましょう。"
    rw [Real.sq_sqrt (mul_nonneg ha hb), mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hb]

NewTheorem Real.sqrt_nonneg mul_nonneg mul_pow

Conclusion "
紙では、積の平方根と平方根どうしの積がともに0以上であることを確かめます。前者の平方は ab です。後者も平方を因子ごとに計算すると ab になります。同じ平方を持つ非負の実数は一つに決まるため、二つの式は等しくなります。

ここでは `ha` と `hb` を使って a,b,ab の平方根の平方を元の数に戻しました。`Real.sqrt_nonneg` は平方根自体の非負性を示す定理で、`Real.sq_sqrt` は平方根の平方を元に戻す定理です。後者には元の数が非負である条件が必要です。
"
