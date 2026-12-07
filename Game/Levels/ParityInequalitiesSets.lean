import Game.Levels.ParityInequalitiesSets.L01_EvenAdd
import Game.Levels.ParityInequalitiesSets.L02_SquareSumInequality
import Game.Levels.ParityInequalitiesSets.L03_ConsecutiveProductEven
import Game.Levels.ParityInequalitiesSets.Prep_InterSubsetLeft
import Game.Levels.ParityInequalitiesSets.L04_InterAssoc
import Game.Levels.ParityInequalitiesSets.L05_InterUnionSubset
import Game.Levels.ParityInequalitiesSets.L06_PositiveDelta
import Game.Levels.ParityInequalitiesSets.L07_OddAdd
import Game.Levels.ParityInequalitiesSets.L08_SquareLowerBound
import Game.Levels.ParityInequalitiesSets.L09_ShiftedProductEven
import Game.Levels.ParityInequalitiesSets.L10_DifferenceMultipleOfThree
import Game.Levels.ParityInequalitiesSets.L11_WeightedSquareSum
import Game.Levels.ParityInequalitiesSets.L12_SquareSumCounterexample

World "ParityInequalitiesSets"
Title "偶奇・不等式・集合の証明"

Introduction "
第4回では、整数が偶数か奇数かで場合を分けたり、2乗が0以上であることから不等式を示したりします。集合の問題では、一つの要素がどの集合に入るかを考えます。第2回で学んだ「かつ」と「または」が、集合の共通部分や和集合でも使えます。

証明を書くときは、仮定から取り出した値を区別し、示すべき命題や途中の事実を必要に応じて明記しましょう。第1・2問のクリア後には、読みやすさを意識した別の書き方も紹介します。

1〜7問目は Chat の案内に沿って進めます。8〜13問目は、使えそうな定義や定理を自分で選ぶ演習です。考え方のヒントは必要なときに開けます。
"

Conclusion "第4回をクリアしました。整数の偶奇で場合を分け、2乗の性質で不等式を示し、要素が集合に入る条件を使って包含関係を証明しました。

通常の Lean ファイル（例えば VSCode の `.lean` ファイル）では、`--` から行末までをコメントとして書き、証明の段階や式の目的を読者に伝えることもできます。コメントは証明状態を変えません。このゲームではコメントの入力を練習する必要はありません。証明の短さだけでなく、どの仮定から何を導いたかが伝わることを意識しましょう。"
