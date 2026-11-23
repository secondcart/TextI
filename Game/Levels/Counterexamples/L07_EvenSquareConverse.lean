import Game.Doc.Counterexamples
import Game.Levels.ContrapositionParity.L05_EvenOfEvenSquare

World "Counterexamples"
Level 8
Title "偶数の命題で矢印の向きを確かめる"

Introduction "
### 逆向きの主張に根拠を付ける
> **主張**　整数 n の平方が偶数なら、n も偶数である。
>
> **議論**　n が偶数なら n² は偶数である。よって n² が偶数なら n も偶数である。

引用した事実は `IsEven n → IsEven (n ^ 2)` です。求める向きでは、左辺の仮定と右辺の結論が入れ替わっています。今回の主張を確かめるには、矢印が現在のゴールと同じ向きの定理を Theorems から探しましょう。
"

/-- `n ^ 2` が偶数であるとき、元の整数 `n` も偶数であることを示してください。 -/
Statement (n : ℤ) : IsEven (n ^ 2) → IsEven n := by
  Hint "`even_of_even_square_custom` は、整数を受け取ると、2乗の偶数性から元の数の偶数性を導く証明です。`exact even_of_even_square_custom {n}` で使いましょう。"
  exact even_of_even_square_custom n

Conclusion "仮定と結論の位置を読み取り、必要な向きの定理を選べました。"
