import Game.Doc.ParityInequalitiesSets

World "ParityInequalitiesSets"
Level 5
Title "共通部分と和集合を組み合わせる"

Introduction "
### 和集合と「または」
`B ∪ C` は `B` と `C` の和集合です。`x ∈ B ∪ C` は、`x` が `B` または `C` に入っているという意味です。両方に入っている場合も含みます。

今回、`x` が左側の集合に入っていれば、`x` は `A` に入り、さらに `B` と `C` の少なくとも一方に入ります。`x` が `B` に入る場合と `C` に入る場合に分け、それぞれ右側の和集合に入ることを示しましょう。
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
    Hint "`⟨{ha}, {hb}⟩` は、二つの仮定を組にして『かつ』を示す書き方です。`exact ⟨{ha}, {hb}⟩` で、両方の集合に入ることを示しましょう。"
    exact ⟨ha, hb⟩
  · Hint "この場合は `{x}` が `{C}` にも入っています。`right` で `{A} ∩ {C}` の方を選びましょう。"
    right
    Hint "`{A}` に入る証明と `{C}` に入る証明を `exact ⟨{ha}, {hc}⟩` で組にしましょう。"
    exact ⟨ha, hc⟩

Conclusion "和集合の仮定で場合分けし、どちらの場合にも右側の和集合に入ることを示しました。"
