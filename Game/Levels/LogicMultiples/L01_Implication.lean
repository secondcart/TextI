import Game.Doc

World "LogicMultiples"
Level 1
Title "PならばP"

Introduction "
### 「ならば」を読む
`P : Prop` は、`P` が真偽を問える主張（命題）であることを表します。`P → P` は「`P` が成り立つなら、`P` が成り立つ」という意味です。まず `P` が成り立つと仮定して、そこから結論の `P` を示します。

### 仮定に名前をつける
`intro` は、矢印の左側を仮定として使えるようにするタクティクです。`intro hp` と入力し、仮定に `hp` という名前をつけましょう。Typewriter では、タクティクを1つずつ入力して Enter で実行します。
"

/-- `P` が成り立つと仮定し、`P` を示してください。 -/
Statement (P : Prop) : P → P := by
  intro hp
  Hint "ゴールは `P` で、仮定 `{hp}` がすでに `P` の証明です。`exact` は、そのまま使える証明を指定するタクティクです。`exact {hp}` を実行しましょう。"
  exact hp

NewTactic intro exact

Conclusion "`intro` で仮定を使えるようにし、その仮定を `exact` でゴールの証明に使いました。"
