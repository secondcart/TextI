import Game.Doc

World "LogicMultiples"
Level 3
Title "PかつQからPを取り出す"

Introduction "
### 「かつ」の仮定を使う
今回は `P ∧ Q` が成り立つと仮定して、`P` を示します。`P ∧ Q` の証明には、両方の命題の証明が含まれています。ゴールに必要な方をどう取り出せるか考えてみましょう。

### タクティクを振り返る
`intro h` で、「かつ」の仮定を `h` と名付けましょう。`exact` にはゴールを示す証明を渡します。
"

/-- `P ∧ Q` の仮定から、左側の `P` を示してください。 -/
Statement (P Q : Prop) : P ∧ Q → P := by
  intro h
  Hint "連言の証明の名前に `.1` を付けると左側、`.2` を付けると右側の証明を取り出せます。`exact {h}.1` で左側の証明をゴールに使いましょう。"
  exact h.1

Conclusion "`P ∧ Q` の仮定から左側の証明を取り出し、`P` を示しました。"
