import Game.Doc.ContrapositionParity
import Game.Levels.ContrapositionParity.L02_OddSquare
import Game.Levels.ContrapositionParity.L03_NotEvenIsOdd
import Game.Levels.ContrapositionParity.L04_OddNotEven


/--
**Leanでの定理名：** `even_of_even_square_custom`

### 数学的な意味

整数の2乗が偶数なら、元の整数も偶数です。

### 使用例

整数 n に対しゴールが `IsEven n` のとき、次のように書けます。

```lean
apply even_of_even_square_custom
```

`IsEven (n ^ 2)` を示します。

変数や仮定の名前は例です。実際のゴールに合わせて読み替えてください。
-/
TheoremDoc even_of_even_square_custom as "2乗が偶数なら元の整数も偶数（even_of_even_square_custom）"

World "ContrapositionParity"
Level 5
Title "2乗が偶数なら元の整数も偶数"

Introduction "
### 対偶で証明する
今回示すのは、`n ^ 2` が偶数なら `n` が偶数であるという命題です。第1問で学んだ対偶をとると、「`n` が偶数でなければ `n ^ 2` も偶数ではない」になります。`contrapose` は、矢印でつながったゴールをその対偶に変えるタクティクです。

対偶にしたあとは、直前の三つの問題で示した定理を使います。偶数でない整数は奇数で、その2乗も奇数です。奇数は偶数ではないので、最後の結論までつながります。
"

/-- `n ^ 2` が偶数なら `n` も偶数であることを、対偶を使って示してください。 -/
Statement even_of_even_square_custom (n : ℤ) :
    IsEven (n ^ 2) → IsEven n := by
  Hint "`contrapose` で、ゴールを `¬ IsEven n → ¬ IsEven (n ^ 2)` に変えましょう。"
  contrapose
  Hint "`intro hn` で、`n` が偶数でないという仮定 `hn` を受け取りましょう。"
  intro hn
  Hint (strict := true) "第3問の `not_even_is_odd` を使い、`{n}` が奇数であるという補助命題を証明しましょう。補助命題は証明と一緒に入力します。`have hodd : IsOdd {n} := by apply not_even_is_odd; exact {hn}` と書きましょう。完了すると名前の付いた事実を元のゴールで利用できます。"
  have hodd : IsOdd n := by apply not_even_is_odd; exact hn
  Hint (strict := true) "第2問の `odd_square_custom` で、`{n} ^ 2` が奇数だと示しましょう。補助命題は証明と一緒に入力します。`have hodd_sq : IsOdd ({n} ^ 2) := by apply odd_square_custom; exact {hodd}` と書きましょう。完了すると名前の付いた事実を元のゴールで利用できます。"
  have hodd_sq : IsOdd (n ^ 2) := by apply odd_square_custom; exact hodd
  Hint "最後は第4問の `odd_not_even_custom` を適用します。`n ^ 2` が奇数であるという仮定は、すでに `{hodd_sq}` で証明されています。"
  apply odd_not_even_custom
  exact hodd_sq

NewTactic contrapose

Conclusion "
対偶をとると、次の三段階で結論へ到達できます。

1. `¬ IsEven n` から、`not_even_is_odd` により `IsOdd n`。
2. `IsOdd n` から、`odd_square_custom` により `IsOdd (n ^ 2)`。
3. `IsOdd (n ^ 2)` から、`odd_not_even_custom` により `¬ IsEven (n ^ 2)`。

`have ... := by ...` の中で `apply` と `exact` を使い、既習の定理をつないでいます。
"
