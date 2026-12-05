import Game.Doc.Counterexamples
import Game.Levels.ContrapositionParity

World "Counterexamples"
Level 8
Title "結論が正しくても証明が正しいとは限らない"

Introduction "
### 主張の真偽と証明の正否
第7回では、整数が偶数であることと、その平方が偶数であることは同値であると証明しました。ところで、次の議論は正しいでしょうか。

> **主張**　整数 n の平方が偶数なら、n も偶数である。
>
> **議論**　n が偶数なら n² は偶数である。よって n² が偶数なら n も偶数である。

結論自体は真ですが、提示された議論だけでは証明になっていません。引用した事実は `IsEven n → IsEven (n ^ 2)` であり、示したい主張は `IsEven (n ^ 2) → IsEven n` です。一般に、ある含意が真であることだけから、その逆も真であるとは結論できません。

今回は逆向きの命題を否定する反例を探す問題ではありません。第5回で別に証明した定理を Theorems から探し、逆向きの命題に正しい根拠を与えましょう。
"

/-- `n ^ 2` が偶数であるとき、元の整数 `n` も偶数であることを示してください。 -/
Statement (n : ℤ) : IsEven (n ^ 2) → IsEven n := by
  Hint "今回は平方が偶数であることから元の整数が偶数であることを示します。第5回で証明した `even_of_even_square_custom` が必要な向きの定理です。`intro hsq` で仮定を導入し、`apply even_of_even_square_custom`、`exact hsq` と進めましょう。"
  intro hsq
  apply even_of_even_square_custom
  exact hsq

Conclusion "逆向きの命題に、第5回で証明した定理という正しい根拠を与えました。

### 診断の確認
- 主張自体は真です。
- 最初に提示された論証は不十分です。偶数なら平方も偶数という事実だけでは、その逆向きは示せません。

今回は逆も真なので、逆向きの主張に対する反例はありません。第7回の同値命題は、両方向にそれぞれ根拠があるからこそ成り立ちます。結論の真偽と、そこに至る証明の正否は区別しましょう。
"
