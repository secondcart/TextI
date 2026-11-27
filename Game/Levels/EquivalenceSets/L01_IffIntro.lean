import Game.Doc.EquivalenceSets

World "EquivalenceSets"
Level 3
Title "二つの向きから同値を示す"

Introduction "
### 同値とは
`P ↔ Q` は「`P` と `Q` が同値である」と読みます。`P` が成り立てば `Q` が成り立ち、`Q` が成り立てば `P` が成り立つ、という二つの向きを示す必要があります。

この問題では、二つの向きがそれぞれ `hpq : P → Q` と `hqp : Q → P` として与えられています。`constructor` でゴールを分けると、一つずつ手元の証明を使えます。

"

/-- `P → Q` と `Q → P` の証明を使って、`P ↔ Q` を示してください。 -/
Statement (P Q : Prop)
    (hpq : P → Q) (hqp : Q → P) :
    P ↔ Q := by
  Hint "`constructor` で、同値を示すゴールを二つの向きに分けましょう。"
  constructor
  · Hint "最初のゴールは `{P} → {Q}` です。`exact {hpq}` で、手元の証明を使いましょう。"
    exact hpq
  · Hint "次のゴールは `{Q} → {P}` です。`exact {hqp}` で示しましょう。"
    exact hqp

Conclusion "
`P` から `Q` へ、`Q` から `P` へと進む二つの証明を合わせて、同値を示しました。

### 補足：同値の二つの向きを取り出す
すでに `h : P ↔ Q` が証明されている場合は、`h.mp` で `P → Q`、`h.mpr` で `Q → P` の証明を取り出せます。今回は `constructor` で二つの向きをそれぞれ証明できれば十分です。
"
