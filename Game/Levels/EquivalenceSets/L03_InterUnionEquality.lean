import Game.Doc.EquivalenceSets

/-- `Or.inl hp` は、左の命題 `P` の証明 `hp` から `P ∨ Q` を示します。 -/
DefinitionDoc Or.inl as "またはの左側から証明を作る"

/-- `Or.inr hq` は、右の命題 `Q` の証明 `hq` から `P ∨ Q` を示します。 -/
DefinitionDoc Or.inr as "またはの右側から証明を作る"

World "EquivalenceSets"
Level 5
Title "共通部分と和集合の分配を示す"

Introduction "
### 集合の等号を要素で調べる
二つの集合が等しいとは、どの要素も、一方に入るときにもう一方にも入るということです。集合の等号がゴールのときに `ext x` と書くと、任意の要素 `x` について、左の集合に入ることと右の集合に入ることが同値だと示すゴールになります。

### 「かつ」と「または」を組み替える
これまでと同じく、共通部分に入るとは両方の集合に入ること、和集合に入るとは少なくとも一方に入ることです。`Or.inl` と `Or.inr` は、それぞれ左側と右側の証明から「または」の証明を作ります。例えば `⟨ha, Or.inl hb⟩` は、`A` に入る証明 `ha` と、`B` に入る証明 `hb` から作った `B ∪ C` に入る証明を組にしたものです。
"

/-- `A ∩ (B ∪ C)` と `(A ∩ B) ∪ (A ∩ C)` が同じ集合であることを示してください。 -/
Statement {α : Type*} (A B C : Set α) :
    A ∩ (B ∪ C) = (A ∩ B) ∪ (A ∩ C) := by
  Hint "`ext x` を実行して、集合の等号を一つの要素 `x` についての同値に変えましょう。"
  ext x
  Hint "`constructor` で、`{x}` が左の集合に入れば右にも入ることと、右の集合に入れば左にも入ることを示すゴールに分けましょう。"
  constructor
  · Hint "まず左から右です。`intro hx` で、`{x}` が左の集合に入るという仮定を受け取りましょう。"
    intro hx
    Hint "`rcases {hx} with ⟨ha, hbc⟩` で、`{x}` が `{A}` に入ることと、`{B} ∪ {C}` に入ることを取り出しましょう。"
    rcases hx with ⟨ha, hbc⟩
    Hint "`rcases {hbc} with hb | hc` で、和集合の二つの場合に分けましょう。"
    rcases hbc with hb | hc
    · Hint "`{x}` は `{B}` に入っているので、`left` で `{A} ∩ {B}` の側を選びましょう。"
      left
      Hint "二つの所属の証明を `exact ⟨{ha}, {hb}⟩` で組にしましょう。"
      exact ⟨ha, hb⟩
    · Hint "`{x}` は `{C}` に入っているので、`right` で `{A} ∩ {C}` の側を選びましょう。"
      right
      Hint "この場合も、`exact ⟨{ha}, {hc}⟩` で二つの証明を組にしましょう。"
      exact ⟨ha, hc⟩
  · Hint "次は右から左です。`intro hx` で、`{x}` が右の和集合に入るという仮定を受け取りましょう。"
    intro hx
    Hint "`rcases {hx} with hab | hac` で、`{A} ∩ {B}` に入る場合と `{A} ∩ {C}` に入る場合に分けましょう。"
    rcases hx with hab | hac
    · Hint "`rcases {hab} with ⟨ha, hb⟩` で、`{x}` が `{A}` と `{B}` のそれぞれに入ることを取り出します。"
      rcases hab with ⟨ha, hb⟩
      Hint "`Or.inl {hb}` で、`{x}` が `{B} ∪ {C}` に入る証明を作れます。`exact ⟨{ha}, Or.inl {hb}⟩` で組にしましょう。"
      exact ⟨ha, Or.inl hb⟩
    · Hint "`rcases {hac} with ⟨ha, hc⟩` で、`{x}` が `{A}` と `{C}` に入ることを取り出します。"
      rcases hac with ⟨ha, hc⟩
      Hint "今度は `Or.inr {hc}` で、`{x}` が `{B} ∪ {C}` に入る証明を作れます。`exact ⟨{ha}, Or.inr {hc}⟩` で組にしましょう。"
      exact ⟨ha, Or.inr hc⟩

NewTactic ext
NewDefinition Or.inl Or.inr

Conclusion "どの要素についても二つの集合に入る条件が同値なので、集合の等号を示せました。"
