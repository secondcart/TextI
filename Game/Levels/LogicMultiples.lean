import Game.Levels.LogicMultiples.L01_Implication
import Game.Levels.LogicMultiples.L02_AndIntro
import Game.Levels.LogicMultiples.L03_AndLeft
import Game.Levels.LogicMultiples.L04_OrIntro
import Game.Levels.LogicMultiples.L05_OrCases
import Game.Levels.LogicMultiples.L06_VacuousImplication
import Game.Levels.LogicMultiples.L07_DeMorgan
import Game.Levels.LogicMultiples.L08_NegatedImplication
import Game.Levels.LogicMultiples.L09_Multiples
import Game.Levels.LogicMultiples.L10_MultiplesConverse
import Game.Levels.LogicMultiples.L11_MultipleNotation

World "LogicMultiples"
Title "命題論理と倍数の証明"

Introduction "
第2回では、「もし〜ならば」「かつ」「または」「〜でない」を使って命題を組み立て、仮定として受け取った命題から何が言えるかを学びます。最後に、10の倍数と5の倍数の関係を両方向から調べます。

`P → Q` は、`P` が真で `Q` が偽のときにだけ偽になります。そこで `P` は `Q` の**十分条件**、`Q` は `P` の**必要条件**と呼ばれます。例えば、10の倍数であることは5の倍数であるための十分条件です。10の倍数なら必ず5の倍数なので、5の倍数であることは10の倍数であるための必要条件です。
"

Conclusion "第2回をクリアしました。仮定を受け取り、結論に必要なゴールを分けたり、場合分けをしたりして証明を進めました。倍数の問題では、仮定から取り出した等式を使って、必要な整数を選びました。"
