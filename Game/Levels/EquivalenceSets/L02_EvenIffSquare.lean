import Game.Doc.EquivalenceSets
import Game.Levels.Even.L02_EvenSquare
import Game.Levels.ContrapositionParity.L05_EvenOfEvenSquare

/-- 整数 `n` が偶数であることと、その2乗が偶数であることは同値です。 -/
TheoremDoc even_iff_even_square as "整数とその2乗の偶数性は同値"

World "EquivalenceSets"
Level 4
Title "整数とその2乗の偶数性は同値"

Introduction "
第1回の `even_square` では、整数が偶数ならその2乗も偶数だと示しました。第5回の `even_of_even_square_custom` では、その2乗が偶数ならもとの整数も偶数だと示しました。

今回のゴールは `IsEven n ↔ IsEven (n ^ 2)` です。`constructor` で同値を二つの向きに分け、以前の定理をそれぞれ使いましょう。
"

/-- 整数 `n` が偶数であることと `n ^ 2` が偶数であることが同値だと示してください。 -/
Statement even_iff_even_square (n : ℤ) :
    IsEven n ↔ IsEven (n ^ 2) := by
  Hint "`constructor` で、整数とその2乗のどちらから出発するかによって、ゴールを二つに分けましょう。"
  constructor
  · Hint "第1回で示した `even_square` を使います。`even_square {n}` は `{n}` が偶数ならその2乗も偶数だという証明なので、`exact even_square {n}` と書けます。"
    exact even_square n
  · Hint "2乗からもとの整数へ進む向きには、第5回の定理を使います。`exact even_of_even_square_custom {n}` と書きましょう。"
    exact even_of_even_square_custom n

Conclusion "以前に示した二つの定理を組み合わせ、整数の偶数性とその2乗の偶数性が同値だと示しました。"
