import Game.Doc

World "LogicMultiples"
Level 7
Title "「または」を否定する"

Introduction "
### 否定と矛盾
`¬ P` は「`P` は成り立たない」という意味です。Lean では `P → False` と同じ扱いです。`False` は成り立たないことを表す命題です。`¬ P` を示すには、いったん `P` が成り立つと仮定し、その仮定から `False` が導かれることを示します。これを矛盾を導くといいます。

### 両方の向きを示す
`A ↔ B` は「`A` ならば `B`」と「`B` ならば `A`」が両方成り立つという意味です。今回は「`P` または `Q` が成り立つことはない」と「`P` も `Q` も成り立たない」が同じ条件であることを示します。この関係をド・モルガンの法則と呼びます。どちらの向きで何を仮定し、どの仮定を組み合わせると矛盾になるか考えましょう。

Typewriter では、上にあるゴールから順に、タクティクを一つずつ実行できます。途中でゴールが増えたときは、いま表示されているゴールと仮定を確認しましょう。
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

Conclusion "左から右と右から左を示したので、二つの条件が同じだと証明できました。"
