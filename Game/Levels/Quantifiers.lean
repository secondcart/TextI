import Game.Levels.Quantifiers.L01_NonnegativeSquare
import Game.Levels.Quantifiers.L02_ExistsSquareNine
import Game.Levels.Quantifiers.L03_PositiveSquare
import Game.Levels.Quantifiers.L04_PositiveSquareNine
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
import Game.Levels.Quantifiers.L15_UniformZeroProduct

World "Quantifiers"
Title "全称命題・存在命題と不等式"

Introduction "
第3回では、実数を題材に「すべての数について成り立つ」と「条件を満たす数が存在する」を区別して証明します。はじめに二つの記号の読み方を学び、次に、数を選んで不等式を示したり、一つの反例を使って主張を否定したりします。

`∀ x, P x → Q x` は、条件 `P x` を満たすすべての `x` について `Q x` を示します。`∃ x, P x ∧ Q x` は、同じ `x` が条件 `P x` と `Q x` の両方を満たすことを示します。後半では、量化記号の順序や、命題同士のつなぎ方で意味がどう変わるかを確かめます。

1〜8問目は Chat の案内に沿って進めます。9〜15問目は、どの数を選ぶか、どの証明方法を使うかを自分で考える演習です。
"

Conclusion "第3回をクリアしました。すべての数について示す場面、条件に合う数を一つ選ぶ場面、反例を使って主張を否定する場面をそれぞれ証明しました。"
