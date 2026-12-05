import Game.Doc.Induction

open scoped BigOperators

set_option tactic.hygienic true

/--
**Leanでの定理名：** `sum_first_n`

### 数学的な意味

0から `n` までの自然数の和は `n * (n + 1) / 2` です。

### 使用例

自然数 n に対しゴールが `(∑ i ∈ Finset.range (n + 1), i) = n * (n + 1) / 2` のとき、次のように書けます。

```lean
exact sum_first_n n
```

和の公式を適用します。

変数や仮定の名前は例です。実際のゴールに合わせて読み替えてください。
-/
TheoremDoc sum_first_n as "0からnまでの自然数の和（sum_first_n）"

World "Induction"
Level 7
Title "自然数の和の公式を帰納法で示す（応用）"

Introduction "
### これまでの帰納法を和の公式に応用する
第2・3問で習った `Finset.range`、有限和、`Finset.sum_range_succ` を使います。今度は自然数の割り算を含む、もう少し難しい公式に挑戦します。

### 和の公式を Lean で表す
`Finset.range (n + 1)` の要素は0から `n` までです。0を足しても和は変わらないので、この範囲での和が `n * (n + 1) / 2` になることを示せば、1から `n` までの和の公式が得られます。`n = 0` の場合もこの式に含まれます。

### 割り算を掛け算に帰着する
自然数の割り算は、たとえば `5 / 2 = 2` のように小数部分を切り捨てます。分子が `2 * S` と書ければ、2で割った値はちょうど `S` です。今回は `Nat.div_eq_of_eq_mul_right` を使い、(1) 分母の `2` が正であること、(2) 分子が和の2倍であること、の順に示します。`symm` は等式の左右を交換するタクティクです。

### 次の項を足す
範囲の上端を一つ増やすと、それまでの和に最後の項を足すことになります。`Finset.sum_range_succ` は、この関係を Lean で表した定理です。`mul_add` は `a * (b + c) = a * b + a * c` を示し、`← ih` は仮定の等式を逆向きに使う指定です。
"

/-- 自然数 `n` までの和の公式を示してください。 -/
Statement sum_first_n (n : ℕ) :
    (∑ i ∈ Finset.range (n + 1), i) = n * (n + 1) / 2 := by
  Hint "まず `symm` で等式の左右を入れ替え、割り算を左辺に置きましょう。"
  symm
  Hint "`Nat.div_eq_of_eq_mul_right` を `apply` すると、まず `0 < 2` と『分子 = 2 × 和』の二つを示すことになります。"
  apply Nat.div_eq_of_eq_mul_right
  Hint "分母の2は正です。`norm_num` で確認しましょう。"
  norm_num
  Hint "残った掛け算の等式を `induction {n}` で基底と帰納段階に分けましょう。"
  induction n
  Hint "0の場合はどちらの辺も0です。`simp` で、0だけの和や0を掛ける式を簡約しましょう。"
  simp
  Hint "帰納段階の変数や仮定に `✝` が付くなど、そのまま参照できない場合は `rename_i k ih` で名前を付けましょう。既に名前を付けた場合は不要です。以下の名前は実際に付けた名前に合わせてください。`Finset.sum_range_succ` で最後の項を分け、`mul_add 2` で2を分配します。最後に `← ih` で、前までの和の2倍を帰納法の仮定から書き換えましょう。"
  rename_i k ih
  rw [Finset.sum_range_succ, mul_add 2, ← ih]
  Hint "残った等式は多項式の計算です。`ring` で確かめましょう。"
  ring

NewTactic symm
NewTheorem Nat.div_eq_of_eq_mul_right mul_add

Conclusion "左右を入れ替えた後、`Nat.div_eq_of_eq_mul_right` で自然数の割り算を掛け算の等式に帰着しました。分母が正であることと、分子が和の2倍であることは別々に示しました。帰納段階では最後の項を分け、`← ih` で帰納法の仮定を逆向きに使っています。

帰納法の仮定は割り算を含む元の公式ではなく、分子が和の2倍になるという等式です。`symm` と `apply` のあとに表示されるゴールを確認してから、帰納法を始めましょう。
"
