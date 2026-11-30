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
第12回では、これまでに学んだ証明方法を組み合わせ、自分で証明の方針を立てます。短いコードを書くことよりも、なぜその方法で証明できるのかを考えましょう。

### 証明を書く前の五つの手順
1. 仮定を確認する。変数の型、与えられた条件、使える事実を確認します。
2. 結論を確認する。最終的に何を示せばよいかを確かめます。
3. 仮定を展開する。必要に応じて定義に戻り、仮定から得られる情報を取り出します。
4. 結論を展開する。定義に戻したり、ゴールの形を読み取ったりして、必要な整数（証人）、等式、不等式、論理的な条件を考えます。
5. 仮定と結論をつなぐ。必要な途中式や定理を選び、証明の方針を立てます。

毎問、まずこの五つを紙やメモで整理してから、Lean に入力しましょう。すべての定義を展開する必要はありません。すでに証明した定理を利用できる場合は、その仮定と結論を確認します。

### ゴールの形から考える証明方法

| 結論や仮定の形 | 確かめること | Lean で試すこと |
| --- | --- | --- |
| `P → Q` | P を仮定し Q を示す | `intro` |
| `∀ x, P x` | 任意の x を取り P x を示す | `intro` |
| `∃ x, P x` | 条件を満たす証人を選ぶ | `use`、`refine` |
| `P ∧ Q` | 両方を示す | `constructor` |
| `P ∨ Q` | 少なくとも一方を示す | `left`、`right` |
| `P ↔ Q` | 二方向の含意を示す | `constructor` |
| `¬ P` | P を仮定し矛盾を導く | `intro` |
| `a = b`（数や式） | 等式をつなぐ。式に応じて整理する | `obtain`、`rw`、`ring` |
| `A = B`（集合） | 任意の要素の所属を比較する | `ext` |
| 場合分けできる仮定がある | 各場合で何が分かるか | `rcases`、`by_cases` |
| `P → Q` を対偶で示したい | Q の否定から P の否定を導く | `contrapose` |
| 結論 P を背理法で示したい | P の否定を仮定して矛盾を導く | `by_contra` |
| 自然数に関する命題 | 基底と帰納段階を示す | `induction` |

この表は候補を示したもので、証明方法を機械的に決めるものではありません。例えば数の等式でも `exact` で既知の定理を使えることがあります。`ring` は適した代数的な式の整理に使う道具で、任意の等式が証明できるわけではありません。

手が止まったら、使っていない仮定、定義に戻せる記号、先に示せそうな等式を探しましょう。定理を使う前には、その定理が必要とする仮定がそろっているか確認します。

第1〜4問は方針の立て方を学ぶ見本です。第5〜7問では方針の一部を自分で考え、第8〜11問ではできるだけ先に自分の方針を立ててから、必要に応じて Next hint でヒントを開きます。

ヒントのコードを読む前に、次に何を示すのかを言葉で考えてみましょう。クリアしたら、使った仮定と途中式が五つの手順のどこに対応しているか振り返ります。
"

Conclusion "第12回をクリアしました。仮定から使える事実を確かめ、結論に必要な数や等式を考えてから、証明を組み立てました。

### 最後の振り返り
第8問の整除、第9問の不等式、第11問の等号成立条件から一つ選び、五つの手順と証明の要点をコードを見ずに書いてみましょう。使った仮定、途中式を選んだ理由、自動化タクティクに任せた計算を言葉で説明できるか確認しましょう。"
