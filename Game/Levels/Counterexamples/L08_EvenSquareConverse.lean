import Game.Doc.Counterexamples
import Game.Levels.ContrapositionParity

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
  Hint "`intro hsq` で、`IsEven (n ^ 2)` を仮定しましょう。次に `even_of_even_square_custom` を `apply` し、最後に `exact hsq` で証明を完成させます。"
  intro hsq
  apply even_of_even_square_custom
  exact hsq

Conclusion "仮定と結論の位置を読み取り、必要な向きの定理を選べました。"
