import Game.Doc.ProofPlanning

/-- 和集合 `A ∪ B` が `B` に等しいことと、`A` が `B` に含まれることは同値です。 -/
TheoremDoc union_eq_iff_subset as "和集合の等号と包含の同値"

World "ComprehensiveReview"
Level 4
Title "和集合が一方の集合に等しくなる条件"

Introduction "
### 同値と集合の等号を読み分ける
`A ∪ B` は、`A` または `B` に属する要素を集めた和集合です。`A ⊆ B` は、`A` のどの要素も `B` に属するという意味です。

ゴールの `↔` は、左右の命題が同値であることを表します。左右のどちらを仮定するかで、示すことがどう変わるかを整理しましょう。集合が等しいと示す必要がある向きでは、各集合の要素について何を確かめればよいか考えてみましょう。
"

/-- 和集合 `A ∪ B` が `B` に等しいことと、`A` が `B` に含まれることが同値であると示してください。 -/
Statement union_eq_iff_subset {α : Type*} (A B : Set α) :
    A ∪ B = B ↔ A ⊆ B := by
  Hint (hidden := true) "まず `constructor` で、同値を二つの向きに分けます。"
  constructor
  · Hint (hidden := true) "一つ目の向きでは `intro h` で集合の等号を受け取ります。次に `intro x hx` で、`{A}` に属する任意の要素 `x` とその所属の証明 `hx` を受け取ります。"
    intro h
    intro x hx
    Hint (hidden := true) "`{x}` は `{A}` に属するので、和集合 `{A} ∪ {B}` にも属します。`have h_union : {x} ∈ {A} ∪ {B} := Or.inl {hx}` と書きます。`Or.inl` は「または」の左側の証明を使います。"
    have h_union : x ∈ A ∪ B := Or.inl hx
    Hint (hidden := true) "等号 `{h}` を使い、`rw [{h}] at {h_union}` で和集合を `{B}` に置き換えます。得られた仮定を `exact {h_union}` で使いましょう。"
    rw [h] at h_union
    exact h_union
  · Hint (hidden := true) "逆の向きでは `intro h` で包含関係を受け取り、`apply Set.Subset.antisymm` で集合の等号を二方向の包含に分けましょう。"
    intro h
    apply Set.Subset.antisymm
    · Hint (hidden := true) "和集合から任意の要素を受け取るため `intro x hx` と書きます。その要素がどちらの集合に属するかを `rcases hx with ha | hb` で場合分けしましょう。"
      intro x hx
      rcases hx with ha | hb
      · Hint (hidden := true) "`{x}` は `{A}` に属します。仮定 `{h}` を使うと `{B}` にも属するので、`exact {h} {ha}` で示せます。"
        exact h ha
      · Hint (hidden := true) "ここでは `{x}` が `{B}` に属する証明がすでにあります。`exact {hb}` でゴールを示せます。"
        exact hb
    · Hint (hidden := true) "今度は `{B}` に属する要素を `intro x hx` で受け取ります。`exact Or.inr hx` と書くと、和集合の所属を表す「または」の右側を満たせます。"
      intro x hx
      exact Or.inr hx

Conclusion "同値の二方向を示し、集合の等号を証明する向きではさらに二方向の包含を使いました。"
