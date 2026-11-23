import Game.Levels.Induction.L08_SumOdd
import Game.Levels.Induction.L02_FiniteSum
import Game.Levels.Induction.L03_SumFirstN
import Game.Levels.Induction.L04_InductionStepAlone
import Game.Levels.Induction.L05_InductionBaseFails
import Game.Levels.Induction.L06_PowTwoGeSucc
import Game.Levels.Induction.L07_StrongInduction
import Game.Levels.Induction.L08_PrimeDivisor
import Game.Levels.Induction.L09_ThreePowerCounterexample
import Game.Levels.Induction.L10_PowTwoGeSquare
import Game.Levels.Induction.L09_SumSquares
import Game.Levels.Induction.L01_NatInduction

World "Induction"
Title "数学的帰納法"

Introduction "
第9回では、自然数が一つずつ増えることを利用して、無限にある自然数について一度に証明します。数学的帰納法には、出発点で主張が成り立つことを確かめる**基底**と、ある数で成り立つと仮定して次の数でも成り立つと示す**帰納段階**の両方が必要です。

奇数の和から始め、自然数の和と不等式を証明します。強い帰納法では、小さいすべての数についての仮定を使って素因数を探します。10〜12問目では、下限を指定する帰納法、平方数の和、足し算の性質の証明に取り組みます。考え方のヒントは必要なときに開けます。
"

Conclusion "第9回をクリアしました。基底と帰納段階を組み合わせ、有限和と不等式を証明しました。強い帰納法では、小さい約数がもつ素因数を元の数の証明に使いました。"
