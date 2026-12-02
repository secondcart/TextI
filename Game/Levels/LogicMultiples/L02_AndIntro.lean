import Game.Doc

World "LogicMultiples"
Level 2
Title "PとQの両方を示す"

Introduction "
### 「かつ」を証明する
`P ∧ Q` は「`P` かつ `Q`」、つまり両方が成り立つという命題です。ここでは `P → Q → P ∧ Q` を証明します。矢印は右側からまとまるので、「`P` を仮定し、さらに `Q` を仮定して、`P ∧ Q` を示す」という意味です。

まず `intro hp hq` で二つの仮定を取り出します。続いて `constructor` を実行すると、`P ∧ Q` が `P` と `Q` の二つのゴールに分かれます。それぞれのゴールに適した仮定を使ってください。
"

/-- `P` と `Q` の仮定を使って、`P ∧ Q` を示してください。 -/
Statement (P Q : Prop) : P → Q → P ∧ Q := by
  Hint (hidden := true) "外側の量化記号や含意を一段ずつ扱います。例えば `intro hp hq` と入力しましょう。名前は自由です。"
  intro hp hq
  Hint "いまのゴールは `P ∧ Q` です。`constructor` で `P` を示すゴールと `Q` を示すゴールに分けましょう。"
  constructor
  Hint "いまのゴールと同じ命題を持つ仮定を `exact` に渡しましょう。このゴールは `exact {hp}` で証明できます。ゴールが残っていれば、同じように画面の仮定から選びます。Typewriter では、それぞれの `exact` を別の入力として実行できます。

このゲームでは枝を区切る記号を入力せず、最初のゴールから順番に1行ずつタクティクを実行します。一つ目が閉じたら次のゴールと、そのゴールで使える仮定を確認しましょう。"
  exact hp
  exact hq

Conclusion "
数学では「`P` と `Q` のそれぞれが成り立つので、`P ∧ Q` が成り立つ」と証明します。Leanでは `constructor` によって二つのゴールに分け、仮定 `hp` と `hq` を使って一つずつ示しました。
"
