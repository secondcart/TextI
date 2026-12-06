import Game.Doc.ProofPlanning
import Game.Levels.ProofPlanning.L04_SqrtMulFromUniqueness


World "ProofPlanning"
Level 5
Title "二つの平均が等しくなる条件を示す"

Introduction "
### 不等式の等号成立条件
正の実数 `a` と `b` について、相加平均 `(a + b) / 2` と相乗平均 `Real.sqrt (a * b)` が等しいことと、`a = b` であることが同値だと示しましょう。

第4問では、二つの平均の差を平方根の差の2乗と関連付けました。今回は平均の差が0のとき、その関係からどんな等式が得られるか考えましょう。逆の向きでは、`a = b` の仮定を使って両方の平均を簡単な形に整理します。

前向きでは何の平方が0だと分かればよいでしょうか。逆向きでは両方の平均がどの値になるでしょうか。`sub_eq_zero` は、二つの実数の差が0であることと、それらが等しいことの同値を表します。今回は平方根の差が0であることから等式を得るために使います。
"

/-- 二つの平均が等しくなる条件が `a = b` であることを示してください。 -/
Statement (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (a + b) / 2 = Real.sqrt (a * b) ↔ a = b := by
  Hint (hidden := true) (strict := true) "第4問で使った平方根の2乗と積の関係を整理しましょう。平均が等しいという仮定を加えると、平方根の差の2乗はどんな値になりますか。"
  have hsa : (Real.sqrt a) ^ 2 = a := by exact Real.sq_sqrt (le_of_lt ha)
  Hint (hidden := true) (strict := true) "もう一方の平方根の平方を元の数に戻します。`have hsb : (Real.sqrt {b}) ^ 2 = {b} := by exact Real.sq_sqrt (le_of_lt {hb})` と入力しましょう。名前は自由に付けられます。"
  have hsb : (Real.sqrt b) ^ 2 = b := by exact Real.sq_sqrt (le_of_lt hb)
  Hint (hidden := true) (strict := true) "積の平方根を平方根どうしの積で表します。`have hmul : Real.sqrt ({a} * {b}) = Real.sqrt {a} * Real.sqrt {b} := by exact sqrt_mul_of_nonneg_custom {a} {b} (le_of_lt {ha}) (le_of_lt {hb})` と入力しましょう。名前は自由に付けられます。"
  have hmul : Real.sqrt (a * b) = Real.sqrt a * Real.sqrt b := by exact sqrt_mul_of_nonneg_custom a b (le_of_lt ha) (le_of_lt hb)
  Hint (hidden := true) (strict := true) "現在のゴールに含まれる二つの条件を、`constructor` で分けて示しましょう。"
  constructor
  intro hmean
  Hint (hidden := true) (strict := true) "平均が等しいことから、(√a−√b)²=a+b−2√(ab)=a+b−2((a+b)/2)=0 です。`nlinarith only` に平方根の平方、積の等式、平均の等号を渡すとこの計算を示せます。平方を同じ数どうしの積と見て、積が0になる条件を使いましょう。`have hzero : (Real.sqrt {a} - Real.sqrt {b}) ^ 2 = 0 := by nlinarith only [{hsa}, {hsb}, {hmul}, {hmean}]` と書きましょう。"
  have hzero : (Real.sqrt a - Real.sqrt b) ^ 2 = 0 := by nlinarith only [hsa, hsb, hmul, hmean]
  Hint (hidden := true) (strict := true) "差の平方を同じ因子の積に書き換えます。`have hprod : (Real.sqrt {a} - Real.sqrt {b}) * (Real.sqrt {a} - Real.sqrt {b}) = 0 := by rw [← pow_two]; exact {hzero}` と入力しましょう。名前は自由に付けられます。"
  have hprod : (Real.sqrt a - Real.sqrt b) * (Real.sqrt a - Real.sqrt b) = 0 := by rw [← pow_two]; exact hzero
  Hint (hidden := true) (strict := true) "零積の性質から、共通の因子である平方根の差が0だと分かります。`have hdiff : Real.sqrt {a} - Real.sqrt {b} = 0 := by rcases mul_eq_zero.mp {hprod} with hleft | hright; exact hleft; exact hright` と入力しましょう。名前は自由に付けられます。"
  have hdiff : Real.sqrt a - Real.sqrt b = 0 := by rcases mul_eq_zero.mp hprod with hleft | hright; exact hleft; exact hright
  Hint (hidden := true) (strict := true) "差が0であることから、`sub_eq_zero.mp` で平方根どうしの等式を得ます。`have hsqrt : Real.sqrt {a} = Real.sqrt {b} := by exact sub_eq_zero.mp {hdiff}` と入力しましょう。名前は自由に付けられます。"
  have hsqrt : Real.sqrt a = Real.sqrt b := by exact sub_eq_zero.mp hdiff
  Hint (hidden := true) (strict := true) "手元の等式や定理を使って書き換えましょう。`rw [{hsqrt}] at {hsa}` と入力します。"
  rw [hsqrt] at hsa
  linarith only [hsa, hsb]
  intro hab
  Hint (hidden := true) "`a = b` を使うと、相乗平均に現れる積を同じ数どうしの掛け算にできます。紙では √(bb)=√b√b=b、相加平均も (b+b)/2=b となります。準備した平方根の等式も、同じ文字を使った形に書き換えてみましょう。"
  rw [hab] at hmul
  rw [hab]
  nlinarith only [hmul, hsb]

NewTheorem sub_eq_zero

Conclusion "平均が等しいときは平方根の差が0になり、元の数も等しくなります。元の数が等しい場合には、両方の平均が同じ値になることも示しました。

### 数学の証明と Lean の計算
前向き：第4問で得た関係 (√a−√b)²=a+b−2√(ab) と、平均が等しいという仮定から平方が0です。`nlinarith only` はこの等式を多項式の計算で確かめています。零積の性質から √a=√b となり、両辺の平方が等しいので a=b です。

逆向き：a=b とすれば、√(ab)=√(bb)=√b√b=(√b)²=b です。相加平均も (b+b)/2=b です。最後の `nlinarith only` はこの等式の組合せを確認します。

二方向で異なる仮定を使っています。第4問の不等式の証明と比べて、今回新たに必要だった推論を自分の言葉で説明してみましょう。"
