import Game.Levels.Quantifiers.L01_NonnegativeSquare
import Game.Levels.Quantifiers.L02_ExistsSquareNine
import Game.Levels.Quantifiers.L03_PositiveSquare
import Game.Levels.Quantifiers.L04_PositiveOppositeSquare
import Game.Levels.Quantifiers.L05_LargerReal
import Game.Levels.Quantifiers.L06_NoLargestReal
import Game.Levels.Quantifiers.L07_NotAllNonnegative
import Game.Levels.Quantifiers.L08_NegatedForallExists
import Game.Levels.Quantifiers.L09_BetweenZeroAndX
import Game.Levels.Quantifiers.L10_ProductZero
import Game.Levels.Quantifiers.L11_NotAlwaysProductOne
import Game.Levels.Quantifiers.L12_NegatedForallExistsTwoLayers
import Game.Levels.Quantifiers.L13_ExistsImplication
import Game.Levels.Quantifiers.L14_ExistsAndImpossible
import Game.Levels.Quantifiers.L15_UpperBoundNonpositive

World "Quantifiers"
Title "全称命題・存在命題と不等式"

Introduction "
### 第3回で学ぶこと

第3回では、実数 `ℝ` を題材に、**すべての数について示す**ことと、**条件に合う数を一つ見つける**ことを区別して証明します。

- `∀ x : ℝ, P x`（全称命題）は、「すべての実数 `x` について `P x` が成り立つ」という意味です。証明では、任意の `x` を `intro x` で受け取り、その `x` について示します。
- `∃ x : ℝ, P x`（存在命題）は、「`P x` を満たす実数 `x` が少なくとも一つある」という意味です。証明では、具体的な `x` を `use ...` で指定し、条件を確認します。

`∀ x, P x → Q x` は、**各** `x` について、`P x` が成り立つなら `Q x` も成り立つという意味です。一方、`∃ x, P x ∧ Q x` では、**同じ一つの** `x` が二つの条件をともに満たさなければなりません。

特に大切なのは**記号の順序**です。`∀ x, ∃ y, ...` なら `x` を見てから `y` を選べますが、`∃ y, ∀ x, ...` なら最初に選んだ一つの `y` をすべての `x` に使う必要があります。この違いを、具体的な不等式や反例で確かめます。

1〜8問目は説明を読みながら進みます。9〜15問目は、まず自分で証明の方針を考え、必要なときだけヒントを開いてください。なお、条件を満たす対象が**存在する**ことと、その対象が**一意**であることは別です。ここでは存在を中心に扱います。
"

Conclusion "第3回をクリアしました。`∀` では任意の対象を扱い、`∃` では証人を選び、全称命題の否定では反例から矛盾を導きました。最後に `∀ x, ∃ y` と `∃ y, ∀ x` の違いを、同じ数を使えるかどうかで振り返ってみましょう。

### 量化と否定の復習（古典論理）
- `¬ (∀ x, P x)` と `∃ x, ¬ P x` は同値です。
- `¬ (∃ x, P x)` と `∀ x, ¬ P x` は同値です。
- `¬ (∀ x, ∃ y, R x y)` は `∃ x, ∀ y, ¬ R x y` と同値です。
- `¬ (∃ x, ∀ y, R x y)` は `∀ x, ∃ y, ¬ R x y` と同値です。
否定を一段ずつ内側に移すと、量化記号が切り替わります。一般に全称の否定から反例の存在を得る向きには古典論理が必要です。紙で量化の順序を説明してみましょう。
"
