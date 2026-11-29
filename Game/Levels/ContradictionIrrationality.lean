import Game.Levels.ContradictionIrrationality.L01_DoubleNegation
import Game.Levels.ContradictionIrrationality.L02_NoLargestInteger
import Game.Levels.ContradictionIrrationality.L09_NotForall
import Game.Levels.ContradictionIrrationality.L10_NotImplication
import Game.Levels.ContradictionIrrationality.L11_IsEvenIffDvd
import Game.Levels.ContradictionIrrationality.L03_EvenOfEvenSquareNat
import Game.Levels.ContradictionIrrationality.L04_CoprimeSquareNe
import Game.Levels.ContradictionIrrationality.L12_SqrtFractionSquare
import Game.Levels.ContradictionIrrationality.L05_SqrtTwoIrrational
import Game.Levels.ContradictionIrrationality.L06_NoSmallestPositive
import Game.Levels.ContradictionIrrationality.L07_LargerPrime
import Game.Levels.ContradictionIrrationality.L13_ThreeDvdNat
import Game.Levels.ContradictionIrrationality.L14_CoprimeSquareThree
import Game.Levels.ContradictionIrrationality.L08_SqrtThreeIrrational

World "ContradictionIrrationality"
Title "背理法・素数・無理数"

Introduction "
第6回では、結論の否定を仮定して矛盾を導く**背理法**を学びます。まず第1〜4問で論理的な背理法を確認し、第5〜9問では偶数・既約分数・√2の無理数性を順番につなげます。全称命題が否定されたときの反例の取り出し方と、含意が成り立たないときの仮定・結論の関係を調べます。

Lean の `ℕ` は0を含みます。自然数でも正とは限らず、分母には0でないという条件が必要です。否定 `¬ P` を示すため P を仮定する証明と、一般の P を示すため ¬P を仮定する古典論理の背理法を区別しましょう。

自然数の問題では、割り切れることと偶数であることを結び付け、二つの数が互いに素だと仮定して矛盾を探します。平方根を既約分数で表せると仮定し、分子と分母の性質から、2と3の平方根が無理数であることを証明します。任意の自然数を超える素数を見つける発展課題にも取り組み、最後に√3の無理数性へ応用します。
"

Conclusion "第6回をクリアしました。背理法で何を仮定するかを整理し、素数の存在と二つの平方根の無理数性を証明しました。"
