import Game.Doc.Induction

open scoped BigOperators

set_option tactic.hygienic true

/-- 0から `n` までの自然数の和は `n * (n + 1) / 2` です。 -/
TheoremDoc sum_first_n as "0からnまでの自然数の和"

World "Induction"
Level 3
Title "自然数の和の公式を帰納法で示す"

Introduction "
### 和の公式を Lean で表す
`Finset.range (n + 1)` の要素は0から `n` までです。0を足しても和は変わらないので、この範囲での和が `n * (n + 1) / 2` になることを示せば、1から `n` までの和の公式が得られます。`n = 0` の場合もこの式に含まれます。

### 割り算を掛け算に帰着する
自然数の割り算は、たとえば `5 / 2 = 2` のように小数部分を切り捨てます。分子が `2 * S` と書ければ、2で割った値はちょうど `S` です。和を `S` と考え、分子が和の2倍であることを証明しましょう。

### 次の項を足す
範囲の上端を一つ増やすと、それまでの和に最後の項を足すことになります。`Finset.sum_range_succ` は、この関係を Lean で表した定理です。
"

/-- 自然数 `n` までの和の公式を示してください。 -/
Statement sum_first_n (n : ℕ) :
    (∑ i ∈ Finset.range (n + 1), i) = n * (n + 1) / 2 := by
  Hint "まず `symm` で等式の左右を入れ替え、割り算を左辺に置きましょう。"
  symm
  Hint "`apply Nat.div_eq_of_eq_mul_right (by norm_num : 0 < 2)` と書くと、分母が正であることを数値計算で示し、分子が和の2倍になることだけがゴールに残ります。"
  apply Nat.div_eq_of_eq_mul_right (by norm_num : 0 < 2)
  Hint "掛け算の等式を、`induction {n}` で基底と帰納段階に分けましょう。"
  induction n
  · Hint "0の場合はどちらの辺も0です。`simp` で、0を掛ける式や0だけを足す和を簡約しましょう。"
    simp
  · Hint "まず `rename_i k ih` で、自然数と帰納法の仮定に名前をつけましょう。次に `rw [Finset.sum_range_succ, mul_add 2, ← ih]` と入力します。最後の項を分け、2を分配し、前までの和の2倍を帰納法の仮定で置き換えます。`←` は等式を逆向きに使う記号です。"
    rename_i k ih
    rw [Finset.sum_range_succ, mul_add 2, ← ih]
    Hint "残った両辺を `ring` で展開して、同じ式であることを確かめましょう。"
    ring

NewTactic symm
NewTheorem Nat.div_eq_of_eq_mul_right mul_add

Conclusion "次の項を分けて帰納法の仮定を使い、自然数の和の公式を証明しました。"
