import Game.Levels.ReadingMathematics.L01_NegativeOdd
import Game.Levels.ReadingMathematics.L02_NotOddFour
import Game.Levels.ReadingMathematics.L03_AmGmCounterexample
import Game.Levels.ReadingMathematics.L04_AmGmNonnegative
import Game.Levels.ReadingMathematics.L05_OddSquareReadable
import Game.Levels.ReadingMathematics.L06_OddExamples
import Game.Levels.ReadingMathematics.L07_SquareSumNoSign

World "ReadingMathematics"
Title "数学書の読み進め方"

Introduction "
第13回では、画面にある短い証明を、確かめる内容を変えながら読み直します。一度目で途中の計算まで理解できなくても、分かったところから読み進めましょう。

1. **命題を読む。** 変数の型を確認し、仮定と結論を区別します。
2. **証明の方針を読む。** 使う定義、途中で必要な等式、仮定を使う箇所を探します。
3. **自分で再現する。** 文から目を離して方針を言い直し、Lean で書きます。途中で止まったら、ゴールから次に必要な事実を考えます。

前半は奇数の例と平方根の不等式を読みます。後半は画面の証明を読み解き、自分の手で組み立て直す演習です。
"

Conclusion "第13回をクリアしました。命題を読み、例を作り、仮定が使われる箇所を確かめてから、画面で読んだ証明を自分の手で組み立て直しました。"
