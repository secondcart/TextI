import Game.Doc.ParityInequalitiesSets

World "ParityInequalitiesSets"
Level 5
Title "共通部分と和集合を組み合わせる"

Introduction "
### 和集合と「または」
`B ∪ C` は `B` と `C` の和集合です。`x ∈ B ∪ C` は、`x` が `B` または `C` に入っているという意味です。両方に入っている場合も含みます。

今回、`x` が左側の集合に入っていれば、`x` は `A` に入り、さらに `B` と `C` の少なくとも一方に入ります。`x` が `B` に入る場合と `C` に入る場合に分け、それぞれ右側の和集合に入ることを示しましょう。

右側の和集合に入ることを示すときは、`left` または `right` でどちら側を選ぶか決めます。選んだ側は共通部分なので、`constructor` で二つの条件に分け、それぞれを証明します。
"

/-- `A ∩ (B ∪ C)` の要素が、すべて `(A ∩ B) ∪ (A ∩ C)` にも入ることを示してください。 -/
Statement {α : Type*} (A B C : Set α) :
    A ∩ (B ∪ C) ⊆ (A ∩ B) ∪ (A ∩ C) := by
  Hint "前の問題と同じように、`intro x hx` で要素と、左側の集合に入るという仮定を受け取りましょう。"
  intro x hx
  Hint "`rcases {hx} with ⟨ha, hbc⟩` で、`{x} ∈ {A}` と `{x} ∈ {B} ∪ {C}` に分けましょう。"
  rcases hx with ⟨ha, hbc⟩
  Hint "`rcases {hbc} with hb | hc` で、`{B}` に入る場合と `{C}` に入る場合に分けましょう。どちらの場合にも仮定 `{ha}` を使えます。"
  rcases hbc with hb | hc
  · Hint "この場合は `{x}` が `{B}` にも入っています。`left` で右側の和集合のうち、左の `{A} ∩ {B}` に入ることを示しましょう。"
    left
    Hint "選んだ共通部分に入るには、`{A}` と `{B}` の両方に入ることが必要です。`constructor` で二つのゴールに分けましょう。"
    constructor
    · Hint "最初は `{x} ∈ {A}` です。仮定 `{ha}` を使いましょう。"
      exact ha
    · Hint "次は `{x} ∈ {B}` です。仮定 `{hb}` を使いましょう。"
      exact hb
  · Hint "この場合は `{x}` が `{C}` にも入っています。`right` で `{A} ∩ {C}` の方を選びましょう。"
    right
    Hint "こちらも共通部分なので、`constructor` で `{A}` と `{C}` の二つの条件に分けましょう。"
    constructor
    · Hint "`{x} ∈ {A}` は、両方の場合に共通する仮定 `{ha}` で示せます。"
      exact ha
    · Hint "`{x} ∈ {C}` は、仮定 `{hc}` で示せます。"
      exact hc

Conclusion "左側の和集合について `rcases` で場合分けし、右側の和集合について `left` または `right` で入る側を選びました。選んだ側は共通部分なので、`constructor` で『両方に入る』という二つの条件を示しました。"
