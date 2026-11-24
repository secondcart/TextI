import Game.Doc

World "LogicMultiples"
Level 7
Title "「または」を否定する"

Introduction "
### ド・モルガンの法則を証明する
今回は `¬ (P ∨ Q) ↔ (¬ P ∧ ¬ Q)` を示します。左辺は「`P` と `Q` のどちらも成り立たない」、右辺は「`P` が成り立たず、しかも `Q` も成り立たない」という意味です。

**左から右：** `¬ (P ∨ Q)` を仮定します。もし `P` が成り立てば `P ∨ Q` も成り立ち、仮定に矛盾します。だから `¬ P`。同様に `¬ Q` も示せます。

**右から左：** `¬ P ∧ ¬ Q` を仮定します。さらに `P ∨ Q` を仮定して場合分けすると、`P` の場合も `Q` の場合も矛盾します。したがって `¬ (P ∨ Q)` です。

`constructor` で同値の二方向に分けてから、それぞれを証明しましょう。今回初めて使う `apply h` は、`h` の結論が現在のゴールに対応するとき、`h` を使うために必要な前提を新しいゴールにするタクティクです。ヒントを必要に応じて開いてください。
"

/-- `P ∨ Q` が成り立たないことと、`P` も `Q` も成り立たないことが同じ条件であると示してください。 -/
Statement (P Q : Prop) : ¬ (P ∨ Q) ↔ (¬ P ∧ ¬ Q) := by
  constructor
  · Hint (hidden := true) "まず左から右を示します。`intro h` で『`P ∨ Q` が成り立たない』という仮定を受け取りましょう。"
    intro h
    Hint (hidden := true) "結論は `¬ P ∧ ¬ Q` です。`constructor` で `¬ P` と `¬ Q` を示す二つのゴールに分けましょう。"
    constructor
    · Hint (hidden := true) "`¬ P` を示すために `intro hp` で `P` を仮定します。次のゴールは `False` です。"
      intro hp
      Hint (hidden := true) "`{h}` は `P ∨ Q → False` として使えます。`apply {h}` は、`False` を得るために必要な前提 `P ∨ Q` を、新しいゴールにします。"
      apply h
      Hint (hidden := true) "仮定 `{hp}` で `P` を示せるので、`left` を使って左側を選びます。"
      left
      Hint (hidden := true) "`exact {hp}` で `P` を示しましょう。"
      exact hp
    · Hint (hidden := true) "次は `¬ Q` です。`intro hq` で `Q` を仮定します。"
      intro hq
      Hint (hidden := true) "ここでも `apply {h}` で、`False` を示すゴールを `P ∨ Q` を示すゴールに変えます。"
      apply h
      Hint (hidden := true) "`right` は、`P ∨ Q` を示すときに右側の `Q` を選ぶタクティクです。今回は仮定 `{hq}` があるので `right` を使います。"
      right
      Hint (hidden := true) "`exact {hq}` で `Q` を示しましょう。"
      exact hq
  · Hint (hidden := true) "今度は右から左です。`intro h hpq` で『`P` も `Q` も成り立たない』と『`P ∨ Q` が成り立つ』を仮定し、矛盾を示します。"
    intro h hpq
    Hint (hidden := true) "`P ∨ Q` の仮定 `{hpq}` に `rcases {hpq} with hp | hq` を使います。`|` の左は `P` が成り立つ場合、右は `Q` が成り立つ場合です。"
    rcases hpq with hp | hq
    · Hint (hidden := true) "`{h}.left` は `¬ P ∧ ¬ Q` の左側、`¬ P` の証明です。これに `P` の証明 `{hp}` を渡すと `False` になります。`exact {h}.left {hp}` を使いましょう。"
      exact h.left hp
    · Hint (hidden := true) "`{h}.right` は `¬ Q` の証明です。今度は `Q` の証明 `{hq}` を渡すので、`exact {h}.right {hq}` で矛盾を示せます。"
      exact h.right hq

NewTactic apply

Conclusion "
### 紙に書く証明の振り返り
左から右は、`P` または `Q` が成り立つと仮定すると `¬ (P ∨ Q)` と矛盾するため、それぞれの否定が成り立つという証明でした。

右から左は、`P ∨ Q` を場合分けし、どちらの場合も `¬ P` または `¬ Q` に矛盾するという証明でした。

Leanでは `constructor` で二方向に分け、`apply` で矛盾を導くのに必要な前提をゴールにし、`rcases` で場合分けしました。
"
