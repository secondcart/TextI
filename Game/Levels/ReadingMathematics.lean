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
第13回では、数学書の証明を読む練習をします。一度目で途中の計算まで理解できなくても構いません。確かめる内容を変えながら何度でも読み直しましょう。

1. **命題を読む。** 変数の型を確認し、仮定と結論を区別します。定義の中で量化されている変数の範囲にも注意します。
2. **証明の方針と根拠を読む。** 使う定義、途中で必要な等式、仮定を使う箇所を探します。「定義より」「簡単な計算から」と書かれていたら、省略された理由を自分で補います。
3. **自分で再現する。** 説明から目を離して方針を言い直し、Lean で書きます。途中で止まったら、ゴールから次に必要な事実を考え、必要に応じて説明やヒントに戻ります。

### 今回の7問で練習すること
- 第1問：定義に現れる変数の範囲を読む。
- 第2問：定義の否定を読む。
- 第3問：仮定を外した主張への反例を調べる。
- 第4問：証明の各行から必要な仮定を調べる。
- 第5問：省略された計算を補い、証明を再構成する。
- 第6問：存在命題とその否定の証明を比較する。
- 第7問：符号の仮定が不要であることを証明から確かめる。

Lean のクリア表示は命題の証明が完成したことを示します。数学的な理解の確認として、クリア後に、なぜその方針を選んだのかを自分の言葉で説明してみましょう。
"

Conclusion "第13回をクリアしました。命題と定義を読み、仮定が使われる箇所を調べ、省略された計算を補い、証明を自分の手で組み立て直しました。

### 最後の振り返り
- 定義の変数の範囲を確認できるか。
- 仮定と結論を区別し、各行の根拠を説明できるか。
- 反例が何を否定しているか、仮定を弱められるかを判断できるか。
- 説明を見ずに証明の骨組みを再現できるか。

すぐに答えられない項目があれば、該当する問題に戻りましょう。次の第14回では、これまでの力を組み合わせて総合演習に取り組みます。"
