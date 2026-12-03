import Game.Levels.ContradictionIrrationality.L05_SqrtTwoIrrational
import Game.Levels.ContradictionIrrationality.L14_CoprimeSquareThree

/--
**Leanでの定理名：** `irrational_sqrt_three_custom`

### 数学的な意味

3の平方根は無理数です。既約分数で表せると、分子と分母が両方とも3で割り切れるためです。

### 使用例

ゴールが `Irrational (Real.sqrt 3)` のとき、次のように書けます。

```lean
exact irrational_sqrt_three_custom
```

ゴールが閉じます。

変数や仮定の名前は例です。実際のゴールに合わせて読み替えてください。
-/
TheoremDoc irrational_sqrt_three_custom as "3の平方根は無理数（irrational_sqrt_three_custom）"

World "ContradictionIrrationality"
Level 14
Title "既約分数の矛盾から3の平方根の無理数性を示す"

Introduction "
### 余りによる証明を平方根の問題に結び付ける
`√3` が有理数なら、互いに素な自然数 `p, q` を使って `√3 = p/q` と表せます。等式の両辺を2乗して分母を払うと、前の問題で両立しないと示した条件が得られます。

第9問で使ったこの流れを、`irrational_sqrt_of_coprime_square_ne` という定理にまとめています。どんな自然数に対しても、平方根の無理数性を示すには、まずどの等式が互いに素な条件と矛盾するかを確かめます。
"

/-- 3の平方根が無理数であることを示してください。 -/
Statement irrational_sqrt_three_custom : Irrational (Real.sqrt 3) := by
  Hint (hidden := true) "`irrational_sqrt_of_coprime_square_ne` を `apply` すると、`√3` の無理数性の代わりに「互いに素な自然数の平方が3倍の関係にならない」というゴールが現れます。"
  apply irrational_sqrt_of_coprime_square_ne
  Hint (hidden := true) "`intro p q hcop` で互いに素な自然数を任意に取り、前の問題の定理 `coprime_square_three_ne` を適用します。"
  intro p q hcop
  apply coprime_square_three_ne
  exact hcop

NewTheorem irrational_sqrt_of_coprime_square_ne

Conclusion "`irrational_sqrt_of_coprime_square_ne` は、「互いに素な分子・分母では `p² = d q²` が起こらない」なら `√d` が無理数だと結論する定理です。`apply` でゴールをその前提に切り替え、前問の `coprime_square_three_ne` を適用しました。√2と√3はどちらも、既約分数の存在を仮定して共通の約数から矛盾を導く証明です。"
