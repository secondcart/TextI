import Game.Levels.Counterexamples.L01_PrimeTwoNotOddContradiction
import Game.Levels.Counterexamples.L02_PrimeTwoCounterexample
import Game.Levels.Counterexamples.L03_FiniteChecks
import Game.Levels.Counterexamples.L04_PrimePolynomialAtForty
import Game.Levels.Counterexamples.L05_PrimePolynomialCounterexample
import Game.Levels.Counterexamples.L06_NonnegativeSquareInjective
import Game.Levels.Counterexamples.L07_SquareNegationEquality
import Game.Levels.Counterexamples.L08_EvenSquareConverse
import Game.Levels.Counterexamples.L09_PositiveSquareThreeAtMostOne
import Game.Levels.Counterexamples.L10_PositiveSquareThreeUnique
import Game.Levels.Counterexamples.L11_SquaresCounterexample
import Game.Levels.Counterexamples.L12_DivisibilityCounterexample
import Game.Levels.Counterexamples.L13_ContinuousNoMaximum
import Game.Levels.Counterexamples.L14_SquaredInequalityCounterexample

import Game.Levels.Counterexamples.L15_SeparateWitnesses

World "Counterexamples"
Title "反例と「証明になっていない」の見分け方"

Introduction "
第10回では、全称命題の反例を探し、議論のどの行に根拠が足りないか調べます。反例は、仮定を満たしながら結論を破る一つの例です。たとえある議論に誤りがあっても、命題自体の真偽は別に確かめます。

証明を読むときは、次の八つを確認しましょう。

- 仮定がすべて使える形でそろっていますか。
- 途中で示した命題は、求められている結論と同じですか。
- 計算を逆にたどるとき、その向きにも根拠がありますか。
- 含意の向きを入れ替えたとき、逆向きも証明していますか。
- いくつかの値での確認だけで、すべての値について言い切っていませんか。
- 場合分けをしたとき、可能な場合をすべて扱っていますか。
- 「ただ一つ」と言うとき、存在と一意性の両方を示していますか。
- 別々の存在命題から取り出した証人を、根拠なく同じ値だと仮定していませんか。

前半は Chat で議論を一行ずつ読み解きます。後半の反例では、条件を破る値を自分で考え、必要なときにヒントを開きましょう。最後の第15問では、偶数を表す証人を根拠なく同じ値にしてはいけない理由を確認します。
"

Conclusion "第10回をクリアしました。反例によって偽の命題を否定することと、正しい主張でも証明が足りない場合を見分けることを学びました。含意の向きや、存在と一意性の両方が示されているかを確かめましょう。

### 自分で診断する（紙の課題）
二つの偶数 a,b を同じ整数 k で a=2k、b=2k と書く証明案は正しいでしょうか。命題自体の真偽と、証明案の正否を分けて答え、最初の誤った行を書き直しましょう。第15問で確かめた証人の区別を利用しましょう。"
