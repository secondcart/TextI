import Game.Levels.ProofPlanning.L01_DividesTransitive
import Game.Levels.ProofPlanning.L03_SquareRootCondition
import Game.Levels.ProofPlanning.L04_SqrtMulFromUniqueness
import Game.Levels.ProofPlanning.L04_AmGmTwo
import Game.Levels.ProofPlanning.L10_AmGmEquality
import Game.Levels.ProofPlanning.L06_AmGmCounterexample
import Game.Levels.ProofPlanning.L07_AmGmNonnegative
import Game.Levels.ProofPlanning.L06_CancelNonzero
import Game.Levels.ProofPlanning.L09_CancelCounterexample
import Game.Levels.ProofPlanning.L08_ReciprocalInequality

World "ProofPlanning"
Title "定理の活用・仮定の吟味・一般化"

Introduction "
第11回では、これまでに証明した定理や Mathlib の定理を組み合わせ、新しい数学的な結果を導きます。どの定理がどの条件で使え、その結論が次の推論にどう役立つかを考えましょう。また、証明を読み直して仮定をどこまで弱められるかを調べます。

### 今回の学習の流れ
- 第1問：整除関係の推移性を定義から証明し、既知の定理による別解と比べます。
- 第2〜5問：平方根の定理に必要な条件をそろえ、平方根の一意性から積の公式を導きます。その公式を使って相加平均・相乗平均の不等式と等号成立条件を示します。
- 第6・7問：正という仮定を外した主張の反例を確かめ、非負まで仮定を弱めても不等式が成り立つことを証明します。
- 第8・9問：零積の性質を使って共通因子を消去し、非零という仮定を外した主張の反例を確かめます。
- 第10問：逆数との和について、不等式と等号成立条件を共通の途中式から証明します。

反例は、条件を外した主張が常に真ではないことを示します。一方、仮定を弱めた定理を証明すると、その定理が使える範囲を広げられます。反例が一つ見つかっただけでは、元の仮定が最も弱い条件であるとは限りません。

方針に迷ったら、仮定と結論を確認し、必要に応じて定義に戻り、使える定理や途中式で両者をつなぐという既習の手順を思い出しましょう。定理の仮定がそろっているかを確かめ、ヒントを開く前にどの事実が次の推論の根拠になるか考えてみましょう。
"

Conclusion "第11回をクリアしました。平方根の一意性から積の公式を導き、その公式を平均の不等式と等号成立条件の証明に使いました。正の仮定を完全に外した主張には反例がありましたが、非負まで弱めれば、0も含めて不等式が成り立つことを証明しました。また、零積の性質と共通因子の非零条件の関係を確認し、最後に逆数の和の不等式と等号成立条件を一つの途中式から導きました。

定理の結論を次の定理の仮定として使えること、仮定の一部を外すと結論が成り立たない場合があることを振り返りましょう。定理を一般化するときは、仮定が証明のどこで使われるかを調べ、弱めた条件でも各推論が成り立つかを確かめます。今回広げた範囲が最も広いとは主張していません。

次の第12回では、これまでの知識を組み合わせて総合演習に取り組みます。"
