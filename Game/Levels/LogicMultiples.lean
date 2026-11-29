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
### この回で学ぶこと
第2回では、命題を「ならば（`→`）」「かつ（`∧`）」「または（`∨`）」「〜でない（`¬`）」で組み立て、その意味と証明のしかたを学びます。最初は `P : Prop` のような一般の命題を使い、最後に整数の倍数へ応用します。

### 論理の約束
このゲームでは大学数学で一般的な古典論理を採用します。任意の命題 P について P または「P でない」が成り立つという排中律を認めます。Lean では背理法などで古典論理の原理を使うことがあります。詳しくは第5・6回で学びます。

### 「ならば」と必要条件・十分条件
`P → Q` は「`P` が成り立てば `Q` が成り立つ」という命題です。`P` が真で `Q` が偽の場合に限って偽になります。

**`P → Q` が成り立つとき**、`P` を `Q` の十分条件、`Q` を `P` の必要条件と呼びます。例えば、整数が10の倍数なら必ず5の倍数です。したがって「10の倍数である」は「5の倍数である」ための十分条件であり、「5の倍数である」は「10の倍数である」ための必要条件です。

### 定理を使う二つの方向
`h : P → Q` と `hp : P` があるとき、`exact h hp` は P から Q を得る前向きの操作です。ゴールが Q なら `apply h` によって、必要な P を示すゴールへ逆向きに進めます。どちらも同じ含意を使います。`apply` は後半で実際に練習します。

### 学び方
ゴールと仮定を確かめ、なぜその操作をするのかを考えながら進めましょう。前半は命題の形とタクティクを対応させ、後半では整数の倍数の定義を使って証明や反例を扱います。
"

Conclusion "
第2回をクリアしました。含意を証明するときは前提を仮定として受け取り、連言では両方の証明を組み立て、選言では証明できる側を選ぶか場合分けをしました。否定を示すときには矛盾を導きました。倍数の問題では、定義に戻って必要な整数を具体的に示したり、反例を一つ挙げて全称命題を否定したりしました。
"
