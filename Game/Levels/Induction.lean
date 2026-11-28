import Game.Levels.Induction.L01_NatInduction
import Game.Levels.Induction.L02_FiniteSum
import Game.Levels.Induction.L03_SumOdd
import Game.Levels.Induction.L04_InductionStepAlone
import Game.Levels.Induction.L05_InductionBaseFails
import Game.Levels.Induction.L06_PowTwoGeSucc
import Game.Levels.Induction.L07_SumFirstN
import Game.Levels.Induction.L08_StrongInduction
import Game.Levels.Induction.L09_PrimeDivisor
import Game.Levels.Induction.L10_ThreePowerCounterexample
import Game.Levels.Induction.L11_PowTwoGeSquare
import Game.Levels.Induction.L12_SumSquares

World "Induction"
Title "数学的帰納法"

Introduction "
第9回では、無限に多くの自然数についての主張を、**基底**と**帰納段階**という二つの手順で証明します。最初は `0 + n = n` のような基本的な等式で、`induction` の各ゴールと帰納法の仮定 `ih` の使い方を学びます。

その後、`Finset.range` と `∑` を使う有限和、帰納段階だけでは十分でない例、不等式を扱います。後半では、自然数の割り算を含む和の公式、**強い数学的帰納法**と素因数の存在、4から始める帰納法、平方数の和へと進みます。

新しい定理は、その問題のIntroductionとTheoremsで意味を確認できます。ヒントは必要なときに開き、各行で何を仮定して何を証明しているかを意識しましょう。
"

Conclusion "第9回をクリアしました。基本的な帰納法から始め、有限和・不等式・強い帰納法へ進みました。証明で帰納法の仮定を使う位置を振り返り、基底だけ／帰納段階だけでは主張全体を証明できないことも確認しておきましょう。"
