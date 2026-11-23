import Game.Doc

World "LogicMultiples"
Level 4
Title "PまたはQを示す"

Introduction "
### 「または」を示す
`P ∨ Q` は「`P` または `Q`」と読み、少なくとも一方が成り立つという意味です。今回の命題では、左側の `P` が成り立つとわかれば、`P ∨ Q` を示せます。右側の `Q` を示せる場合には、`right` で右側を選ぶこともできます。

まず `intro hp` で、矢印の左にある `P` を仮定 `hp` として使えるようにしましょう。
"

/-- `P` が成り立つという仮定から、`P ∨ Q` を示してください。 -/
Statement (P Q : Prop) : P → P ∨ Q := by
  intro hp
  Hint "`left` は、`∨` の左側を示すゴールに切り替えるタクティクです。ここでは仮定がある `P` を選びたいので、`left` を実行しましょう。"
  left
  Hint "ゴールが `P` になりました。ゴールと同じ命題を持つ仮定 `{hp}` を `exact {hp}` で使いましょう。"
  exact hp

NewTactic left right

Conclusion "左側の `P` を示すことで、少なくとも一方が成り立つと証明できました。"
