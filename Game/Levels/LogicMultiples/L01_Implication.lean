import Game.Doc

World "LogicMultiples"
Level 1
Title "PならばP"

Introduction "
### 第1回の復習：「ならば」を証明する
`P : Prop` は、`P` が命題であることを表します。`P → P` は「`P` が成り立つならば、`P` が成り立つ」という主張です。

数学で「`P` と仮定する」と書くのが `intro hp` に対応します。実行すると `hp : P` が仮定に加わり、ゴールは `P` になります。ここで `exact hp` を使えば、仮定そのものを証明として渡せます。画面に表示される `⊢` の右側がいまのゴールです。
"

/-- `P` が成り立つと仮定し、`P` を示してください。 -/
Statement (P : Prop) : P → P := by
  Hint (hidden := true) "外側の量化記号や含意を一段ずつ扱います。例えば `intro hp` と入力しましょう。名前は自由です。"
  intro hp
  Hint "`intro hp` のあと、ゴールは `P`、仮定は `{hp} : P` になっています。`exact {hp}` は、この仮定をそのまま `P` の証明として渡す操作です。"
  exact hp


Conclusion "
数学では「`P` を仮定すれば `P` が従う」と証明します。Leanでは `intro hp` で仮定を取り出し、`exact hp` でそれをゴールに渡しました。`intro` の前後でゴールがどう変わったか確認しましょう。
"
