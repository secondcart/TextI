import Game.Levels.Even
import Game.Levels.LogicMultiples
import Game.Levels.Quantifiers
import Game.Levels.ParityInequalitiesSets
import Game.Levels.ContrapositionParity
import Game.Levels.ContradictionIrrationality
import Game.Levels.EquivalenceSets
import Game.Levels.ExistenceUniqueness
import Game.Levels.Induction
import Game.Levels.Counterexamples
import Game.Levels.ReadableProofs
import Game.Levels.ProofPlanning
import Game.Levels.ReadingMathematics
import Game.Levels.ComprehensiveReview

Title "第I巻"

Introduction "
### Lean 4と数学の証明
Lean 4は、プログラムや数学の証明を書くための言語です。数学の証明とは、言葉の定義やすでにわかっている事実を使って、ある主張がなぜ成り立つのかを順に示すことです。Lean 4では、証明したい主張と、そのための手順をコードで書けます。Lean 4は、書かれた証明がその主張を示しているかを確認します。このゲームでは、証明の途中でまだ示すべきことが「ゴール」として画面に表示されます。

### 18はなぜ偶数なのか
偶数とは、ある整数を2倍した数です。整数には、0、1、2、…のほか、−1、−2、…も含まれます。18が偶数であることを示すには、2倍すると18になる整数を一つ見つけます。9は整数で、18 = 2 × 9 が成り立ちます。したがって、偶数の定義から18は偶数です。Lean 4でも、まず9を選び、次にこの等式が成り立つことを示します。

### この教材の進め方
第1回「偶数」から始めましょう。Chat の案内付きの問題では、説明を読みながらタクティク（証明の一手）を入力します。演習では先に自分で方針を考え、手が止まったときにヒントを開きます。Lean のゴールがすべて解消するとクリアです。

第I巻は全14回です。最初に定義と論理を学び、続いて対偶、背理法、同値、存在と一意性、数学的帰納法を扱います。後半は証明を読んで書き直し、最後の総合演習で問題に合う方法を自分で選びます。
"

Conclusion "第1回から第14回までの証明をクリアし、第I巻の学習を終えました。"

Info "標準ルールでは、その問題で使えるタクティクと定理が Tactics と Theorems に表示されます。項目を開くと、Lean の名前、使い方、定理が必要とする条件を確認できます。"

Languages "ja"
CaptionShort "大学数学では何を読んでいるのか"
CaptionLong "Lean4に慣れていきましょう"

Dependency even → LogicMultiples → Quantifiers → ParityInequalitiesSets → ContrapositionParity → ContradictionIrrationality → EquivalenceSets → ExistenceUniqueness → Induction → Counterexamples → ReadableProofs → ProofPlanning → ReadingMathematics → ComprehensiveReview

MakeGame
