import Game.Doc

World "LogicMultiples"
Level 4
Title "PまたはQを示す"

Introduction "
### 「または」を証明する
`P ∨ Q` は「`P` または `Q`」を意味し、少なくとも一方が成り立てば真です。両方成り立っていても構いません。

今回は `P → P ∨ Q` を示します。`intro hp` で `P` を仮定として受け取れば、`P` が成り立つことは分かっています。そこで `left` で左側の `P` を選び、`exact hp` で証明できます。`right` は右側の `Q` を選ぶタクティクですが、選んだ側は自分で証明する必要があります。

### エラーを読む練習（任意）
P の証明が手元にあるのに、Q の枝を選ぶとどうなるでしょうか。`right` の後に P の証明を `exact` で渡すと、必要な型と実際の型が違うという診断が出ます。Retry（この手からやり直す）で `right` の行に戻り、`left` に直します。どのゴールに戻るかを予想してから試しましょう。
"

/-- `P` が成り立つという仮定から、`P ∨ Q` を示してください。 -/
Statement (P Q : Prop) : P → P ∨ Q := by
  Hint (hidden := true) "外側の量化記号や含意を一段ずつ扱います。例えば `intro hp` と入力しましょう。名前は自由です。"
  intro hp
  Hint "`P ∨ Q` を示すには `P` または `Q` の一方を証明します。仮定 `{hp} : {P}` を使いたいので、`left` で左側の `P` をゴールにしましょう。"
  left
  Hint "ゴールが `P` になりました。ゴールと同じ命題を持つ仮定 `{hp}` を `exact {hp}` で使いましょう。"
  exact hp

NewTactic left right

Conclusion "
`P` の証明があれば、`P ∨ Q` も証明できます。Leanでは `left` で証明する側を選び、`exact hp` でその側を示しました。`left` を選んでも、`Q` が偽だと主張したことにはなりません。
"
