import Game.Topics.Even

World "even"
Level 5
Title "準備：二方向の含意を示す"

Introduction "
### 同値の最初の練習
`P ↔ Q` は P ならば Q、かつ Q ならば P という二つの含意が成り立つという意味です。今回は `P ↔ P` で操作を練習します。`constructor` を実行すると、二方向の含意が別々のゴールになります。各方向では前問の `intro` と `exact` が使えます。

`·` は複数あるゴールのうち一つを扱う目印です。Raw code では枝の中を字下げします。Typewriter ではゴールごとに順に進めましょう。片方が閉じても、もう片方を示すまでは同値の証明は完成していません。
"

/-- 二方向の含意をそれぞれ証明してください。 -/
Statement (P : Prop) : P ↔ P := by
  Hint "`constructor` で二方向に分けます。"
  constructor
  · Hint "左から右です。前問と同じように `intro hp` と `exact hp` を使いましょう。"
    intro hp
    exact hp
  · Hint "右から左も別の含意です。改めて仮定を受け取って結論に渡しましょう。"
    intro hp
    exact hp

NewTactic constructor

Conclusion "両方向で P を仮定し P を示しました。二つのゴールがともに閉じたので同値が証明できました。次は奇数の二つの表示について、各方向で異なる整数を選ぶ練習をします。"
