import Game.Doc

World "LogicMultiples"
Level 8
Title "仮定が真で結論が偽なら含意は偽"

Introduction "
### 「ならば」が成り立たないことを示す
`P → Q` が偽になるのは、`P` は成り立つのに `Q` は成り立たない場合です。そこで `P ∧ ¬ Q → ¬ (P → Q)` を証明します。

`P ∧ ¬ Q` を受け取ると、`P` の証明と `Q → False` が使えます。さらに、もし `P → Q` も成り立つと仮定すれば、`P` から `Q` が得られ、`¬ Q` と矛盾します。

`¬ (P → Q)` は `(P → Q) → False` と同じ意味です。逆方向 `¬ (P → Q) → P ∧ ¬ Q` を一般に示すには古典論理が必要になります。今回はその逆方向までは証明しません。
"

/-- `P` が成り立ち `Q` が成り立たないとき、`P → Q` は成り立たないことを示してください。 -/
Statement (P Q : Prop) : P ∧ ¬ Q → ¬ (P → Q) := by
  Hint (hidden := true) "`¬ (P → Q)` は `(P → Q) → False` と同じです。連言と含意を仮定として受け取りましょう。"
  intro h hpq
  Hint (hidden := true) "`{h}.1` は `{P}`、`{h}.2` は `¬ {Q}` の証明です。`{hpq}` に `{h}.1` を渡して `{Q}` を得てから、`{h}.2` で矛盾を示しましょう。"
  exact h.2 (hpq h.1)

Conclusion "
数学では、`P` と `¬ Q` が成り立つ状況で `P → Q` を仮定すると矛盾すると説明します。Leanでは `hpq h.1` で `Q` を導き、`h.2` でそれを否定して `False` を得ました。(`exact h.2 (hpq h.1)`)
ただし、`hpq: P → Q`、`h: P ∧ ¬ Q`としています。
"
