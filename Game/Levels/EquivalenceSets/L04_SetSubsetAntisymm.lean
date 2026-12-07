import Game.Doc.EquivalenceSets

/--
**Leanでの定理名：** `Set.Subset.antisymm`

### 数学的な意味

`A ⊆ B` と `B ⊆ A` が成り立つなら、`A = B` が成り立ちます。

### 使用例

集合 A, B と `hab : A ⊆ B`、`hba : B ⊆ A` があるとき、次のように書けます。

```lean
exact Set.Subset.antisymm hab hba
```

ゴール `A = B` を示します。

変数や仮定の名前は例です。実際のゴールに合わせて読み替えてください。
-/
TheoremDoc Set.Subset.antisymm as "互いに含まれる集合は等しい（Set.Subset.antisymm）"

World "EquivalenceSets"
Level 7
Title "二方向の包含から集合の等号を示す"

Introduction "
`A ⊆ B` は、`A` の要素がすべて `B` に入ることを表します。逆向きの `B ⊆ A` も成り立つなら、`A` の全要素と `B` の全要素が一致するので `A = B` です。この集合の性質を表す定理は `Set.Subset.antisymm` です。

`apply Set.Subset.antisymm` を使うと、集合の等号を示すために必要な二方向の包含が、それぞれゴールとして表示されます。
"

/-- `A ⊆ B` と `B ⊆ A` の仮定から、`A = B` を示してください。 -/
Statement {α : Type*} (A B : Set α)
    (hAB : A ⊆ B) (hBA : B ⊆ A) :
    A = B := by
  Hint "`apply Set.Subset.antisymm` で、集合の等号を二方向の包含のゴールに分けましょう。"
  apply Set.Subset.antisymm
  Hint "現在の包含のゴールと同じ型の仮定を選び、`exact` で渡しましょう。例えば `exact {hAB}` が使えます。"
  exact hAB
  exact hBA

NewTheorem Set.Subset.antisymm

Conclusion "
### 紙に書くとき
> A ⊆ B より、A の任意の要素は B に属する。B ⊆ A より、B の任意の要素は A に属する。よって両集合は同じ要素からなり、A = B である。

`Set.Subset.antisymm` は、二方向の包含から集合の等号を得る手順をまとめた定理です。
"
