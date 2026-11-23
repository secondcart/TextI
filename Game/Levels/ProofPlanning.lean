import Game.Levels.ProofPlanning.L01_DividesTransitive
import Game.Levels.ProofPlanning.L02_ReuseDivTrans
import Game.Levels.ProofPlanning.L03_SquareRootCondition
import Game.Levels.ProofPlanning.L04_SqrtMulFromUniqueness
import Game.Levels.ProofPlanning.L04_AmGmTwo
import Game.Levels.ProofPlanning.L05_MultiplesThreeSum
import Game.Levels.ProofPlanning.L06_CancelNonzero
import Game.Levels.ProofPlanning.L07_DividesAdd
import Game.Levels.ProofPlanning.L08_ReciprocalInequality
import Game.Levels.ProofPlanning.L09_CancelCounterexample
import Game.Levels.ProofPlanning.L10_AmGmEquality

World "ProofPlanning"
Title "証明を作るための実践手順"

Introduction "
第12回では、仮定と結論を読み、使う定義と必要な途中式を決めてから証明を書きます。ゴールの形から、まず試す方法を選べます。

| 結論や仮定の形 | 確かめること | Lean で試すこと |
| --- | --- | --- |
| 「P ならば Q」 | P を仮定すると何が使えるか | `intro` |
| 「ある数が存在する」 | どの値が条件を満たすか | `use`、`refine` |
| 「P と Q は同値」 | それぞれの向きで何を仮定するか | `constructor` |
| 二つ以上の場合がある | どの場合で何が分かるか | `rcases`、`by_cases` |
| 仮定を直接使いにくい | 結論の否定から何が言えるか | `contrapose`、`by_contra` |
| 自然数が一つずつ増える | 前の段階の結果を次に使えるか | `induction` |

手が止まったら、使っていない仮定、定義に戻せる記号、先に示せそうな等式を探しましょう。定理を使う前には、その定理が必要とする仮定がそろっているか確認します。

前半は Chat の案内に沿って整除関係や平方根の性質を証明し、後半はヒントを必要に応じて開きながら演習に取り組みます。
"

Conclusion "第12回をクリアしました。仮定から使える事実を確かめ、結論に必要な数や等式を考えてから、証明を組み立てました。"
