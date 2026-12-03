import Game.Doc.ProofPlanning


/--
**Leanでの定理名：** `union_eq_iff_subset`

### 数学的な意味

和集合 `A ∪ B` が `B` に等しいことと、`A` が `B` に含まれることは同値です。

### 使用例

集合 A, B と `h : A ⊆ B` があり、ゴールが `A ∪ B = B` のとき、次のように書けます。

```lean
exact (union_eq_iff_subset A B).mpr h
```

包含から等号を示します。逆方向は `.mp` です。

変数や仮定の名前は例です。実際のゴールに合わせて読み替えてください。
-/
TheoremDoc union_eq_iff_subset as "和集合の等号と包含の同値（union_eq_iff_subset）"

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
  Hint (hidden := true) "同値命題は二方向を別々に考えます。"
  constructor
  intro h
  intro x hx
  Hint (hidden := true) (strict := true) "Aの任意の要素は和集合にも属します。所属を表す論理和の左側を `left` で示しましょう。補助命題は証明と一緒に入力します。`have hu : {x} ∈ {A} ∪ {B} := by left; exact {hx}` と書きましょう。完了すると名前の付いた事実を元のゴールで利用できます。"
  have hu : x ∈ A ∪ B := by left; exact hx
  Hint (hidden := true) "和集合を仮定の等号でBに置き換えると、欲しい所属が得られます。"
  rw [h] at hu
  exact hu
  intro h
  Hint (hidden := true) "集合の等号を、任意の要素の所属の同値に帰着させます。`ext x` を使いましょう。"
  ext x
  constructor
  intro hx
  Hint (hidden := true) "和集合への所属は論理和です。`rcases` で場合分けし、包含の仮定が必要な場合を見極めましょう。"
  rcases hx with ha | hb
  exact h ha
  exact hb
  intro hx
  Hint (hidden := true) "Bへの所属が分かっています。和集合への所属を示すには `right` を使えます。"
  right
  exact hx

Conclusion "
同値の二方向を示しました。集合の等号を証明する向きでは `ext` により、任意の要素について所属が同値であることを示しました。包含の仮定は、Aの要素をBの要素とみなす場合に使っています。
"
