import Game.Topics.Even

World "even"
Level 4
Title "準備：PならばPを示す"

Introduction "
### 仮定を受け取って使う
`P : Prop` は、P が命題（真偽を考える主張）であることを表します。`P → P` は、P が成り立つなら P が成り立つという命題です。P が無条件に真だと主張しているのではありません。

紙では『P と仮定する。その仮定から P が成り立つ』と書きます。Lean では `intro hp` で `hp : P` という証明を受け取ると、残るゴールは `P` です。`exact hp` はその証明をゴールに渡します。P は命題、hp は P の証明であり、役割が異なります。
"

/-- P を仮定して P を示す練習です。 -/
Statement (P : Prop) : P → P := by
  Hint "`intro hp` で、含意の左側を仮定として受け取りましょう。"
  intro hp
  Hint "ゴールと同じ命題の証明が仮定にあります。`exact {hp}` で渡しましょう。"
  exact hp

NewTactic intro exact

Conclusion "`intro` は含意の仮定を受け取る操作、`exact` はゴールの証明を渡す操作です。P を無条件に示したのではなく、P を仮定すれば P が従うと示しました。"
