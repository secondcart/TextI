import Game.Doc.ContradictionIrrationality

World "ContradictionIrrationality"
Level 4
Title "含意が偽なら仮定は成り立ち結論は成り立たない"

Introduction "
### 含意が成り立たないとき
第2回では `P ∧ ¬ Q` から `P → Q` の否定が従うことを確かめました。今回は逆向きです。`P → Q` が成り立たないとき、仮定 `P` が成り立ち、結論 `Q` が成り立たないことを示します。

`P` が偽なら、`P` を受け取って矛盾から `Q` を示せます。`Q` が真なら、`P` を受け取って手元の `Q` を使えます。いずれも `P → Q` の否定と矛盾することを使いましょう。
"

/-- `P → Q` の否定から `P ∧ ¬ Q` を示してください。 -/
Statement (P Q : Prop) : ¬ (P → Q) → P ∧ ¬ Q := by
  Hint "`intro h` で含意の否定を受け取ります。次に `constructor` で二つのゴールに分けましょう。"
  intro h
  constructor
  · Hint "`by_contra hp` で `¬ {P}` を仮定し、`apply {h}` で `{P} → {Q}` を示すゴールにします。"
    by_contra hp
    apply h
    Hint "`intro hp'` で `{P}` を受け取ると、`{hp} : ¬ {P}` と両立しません。`contradiction` でこの矛盾を検出しましょう。"
    intro hp'
    contradiction
  · Hint "ゴールの `¬ {Q}` は `intro hq` で `{Q}` を仮定します。`apply {h}` で `{P} → {Q}` を示すゴールに移りましょう。"
    intro hq
    apply h
    Hint "`intro hp` で仮定を受け取ったあと、手元にある `exact {hq}` で結論を示しましょう。"
    intro hp
    exact hq

Conclusion "`¬ (P → Q)` が成り立つなら、`P` が偽であっても `Q` が真であっても `P → Q` を証明できてしまうため矛盾します。したがって `P` は成り立ち、`Q` は成り立ちません。左と右の二つの主張を別々に示した点が重要です。"
