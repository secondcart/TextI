import Game.Levels.ProofPlanning.L01_DividesTransitive
import Game.Levels.ProofPlanning.L02_SquareRootCondition
import Game.Levels.ProofPlanning.L03_SqrtMulFromUniqueness
import Game.Levels.ProofPlanning.L04_AmGmTwo
import Game.Levels.ProofPlanning.L05_AmGmEquality
import Game.Levels.ProofPlanning.L06_CancelNonzero
import Game.Levels.ProofPlanning.L07_CancelCounterexample
import Game.Levels.ProofPlanning.L08_ReciprocalInequality

World "ProofPlanning"
Title "複数の定理を組み合わせて証明する"

Introduction "
第12回では、これまでに証明した定理や Mathlib の定理を組み合わせ、新しい数学的な結果を導きます。証明方法そのものの復習よりも、どの定理がどの条件で使え、その結論が次の推論にどう役立つかを考えましょう。

### 今回の学習の流れ
- 第1問：整除関係の推移性を定義から証明し、既知の定理による別解と比べます。
- 第2〜5問：平方根の定理に必要な条件をそろえ、平方根の一意性から積の公式を導きます。その公式を使って相加平均・相乗平均の不等式と等号成立条件を示します。
- 第6・7問：零積の性質を使って共通因子を消去し、非零という仮定の必要性を反例で確かめます。
- 第8問：逆数との和について、不等式と等号成立条件を共通の途中式から証明します。

方針に迷ったら、仮定と結論を確認し、必要に応じて定義に戻り、使える定理や途中式で両者をつなぐという既習の手順を思い出しましょう。定理の仮定がそろっているかを確かめ、ヒントを開く前にどの事実が次の推論の根拠になるか考えてみましょう。
"

Conclusion "第12回をクリアしました。平方根の一意性から積の公式を導き、その公式を平均の不等式と等号成立条件の証明に使いました。また、零積の性質と共通因子の非零条件の関係を確認し、最後に逆数の和の不等式と等号成立条件を一つの途中式から導きました。

定理の結論を次の定理の仮定として使えること、仮定の一部を外すと結論が成り立たない場合があることを振り返りましょう。第13回では、相加平均・相乗平均の不等式を題材に、定理の仮定を吟味し、どこまで一般化できるかを調べます。"
