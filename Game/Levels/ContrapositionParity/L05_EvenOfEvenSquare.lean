import Game.Doc.ContrapositionParity
import Game.Levels.ContrapositionParity.L02_OddSquare
import Game.Levels.ContrapositionParity.L03_NotEvenIsOdd
import Game.Levels.ContrapositionParity.L04_OddNotEven

/-- 整数の2乗が偶数なら、元の整数も偶数です。 -/
TheoremDoc even_of_even_square_custom as "2乗が偶数なら元の整数も偶数"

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
  Hint "第3問の `not_even_is_odd` に整数と仮定を渡します。`have hodd : IsOdd n := not_even_is_odd n {hn}` と書くと、`n` が奇数であることを `hodd` と名づけられます。"
  have hodd : IsOdd n :=
    not_even_is_odd n hn
  Hint "第2問で、奇数の2乗も奇数だと示しました。`have hodd_sq : IsOdd (n ^ 2) := odd_square_custom n {hodd}` と書き、2乗が奇数であることを `hodd_sq` と名づけましょう。"
  have hodd_sq : IsOdd (n ^ 2) :=
    odd_square_custom n hodd
  Hint "第4問の定理に `n ^ 2` とその奇数の証明を渡します。`exact odd_not_even_custom (n ^ 2) {hodd_sq}` で、`n ^ 2` が偶数でないことを示しましょう。"
  exact odd_not_even_custom (n ^ 2) hodd_sq

NewTactic contrapose

Conclusion "対偶をとると、偶数でないことから奇数を経て、2乗が偶数でないことを示せました。"
