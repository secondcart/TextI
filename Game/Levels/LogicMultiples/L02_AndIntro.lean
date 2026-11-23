import Game.Doc

World "LogicMultiples"
Level 2
Title "PとQの両方を示す"

Introduction "
### 「かつ」を示す
`P ∧ Q` は「`P` かつ `Q`」と読み、両方が成り立つという意味です。今回の命題は、`P` と `Q` がそれぞれ成り立つと仮定して、`P ∧ Q` を示すものです。

前のレベルで学んだ `intro` には、名前を続けて書けます。`intro hp hq` と入力すると、仮定 `hp : P` と `hq : Q` が順に使えるようになります。
"

/-- `P` と `Q` の仮定を使って、`P ∧ Q` を示してください。 -/
Statement (P Q : Prop) : P → Q → P ∧ Q := by
  intro hp hq
  Hint "`constructor` を実行しましょう。`P ∧ Q` のゴールが、左側と右側をそれぞれ示す2つのゴールに分かれます。"
  constructor
  · Hint "いまのゴールと同じ命題を持つ仮定を `exact` に渡しましょう。このゴールは `exact {hp}` で証明できます。ゴールが残っていれば、同じように画面の仮定から選びます。Typewriter では、それぞれの `exact` を別の入力として実行できます。

Raw code では、各ゴールの証明の先頭に `·` を置いて区切ることもできます。同じゴールの続きを書くときは、次の行のタクティクの位置を `·` の右に書いたタクティクにそろえます。`·` は `\\cdot` と入力したあと Tab を押すと入ります。"
    exact hp
  · exact hq

Conclusion "`P` と `Q` を一つずつ示して、両方が成り立つことを証明しました。"
