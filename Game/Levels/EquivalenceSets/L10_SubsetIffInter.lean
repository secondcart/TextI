import Game.Doc.EquivalenceSets

World "EquivalenceSets"
Level 9
Title "部分集合と共通部分の等号の同値"

Introduction "
### 包含と等号を結びつける
`A ⊆ B` は、`A` のどの要素も `B` に入っているという意味です。`A ∩ B = A` は、`A` と `B` の共通部分が `A` と同じ集合だという意味です。

`↔` の両方向を証明します。左から右では、集合の等号を要素の所属で考えます。右から左では、どのように `A` の要素が `B` にも入ると示せるか考えましょう。
"

/-- `A` が `B` の部分集合であることと、`A ∩ B = A` が成り立つことの同値を示してください。 -/
Statement {α : Type*} (A B : Set α) :
    (A ⊆ B) ↔ (A ∩ B = A) := by
  Hint "`constructor` で二方向の含意を示しましょう。"
  constructor
  · Hint "左から右は、`intro hAB` で包含を仮定し、`ext x` と `constructor` で任意の要素についての二方向に分けましょう。"
    intro hAB
    ext x
    constructor
    · Hint "共通部分の要素なら `{A}` の要素でもあります。まず `intro hx` で仮定を受け取りましょう。"
      intro hx
      Hint "`rcases hx with ⟨ha, hb⟩` で、共通部分に入るという仮定を二つの所属に分けます。"
      rcases hx with ⟨ha, hb⟩
      Hint "`ha` が `{x} ∈ {A}` を示しています。"
      exact ha
    · Hint "逆向きでは、`intro hx` で `{A}` の要素であるという仮定を受け取りましょう。"
      intro hx
      Hint "共通部分に入ることを示すために、`constructor` で二つのゴールに分けましょう。"
      constructor
      · Hint "`{x} ∈ {A}` は仮定 `hx` で示せます。"
        exact hx
      · Hint "`{x} ∈ {B}` を示すには、包含の仮定 `hAB` を使いましょう。"
        apply hAB
        Hint "残った `{x} ∈ {A}` は仮定 `hx` で示せます。"
        exact hx
  · Hint "逆向きでは、`intro h` で共通部分と `{A}` の等号を受け取ります。"
    intro h
    Hint "`rw [← {h}]` と書くと、等号 `{A} ∩ {B} = {A}` の右辺を左辺に置き換えます。矢印 `←` は、等式を右から左に使う指定です。"
    rw [← h]
    Hint "ゴールは `{A} ∩ {B} ⊆ {B}` です。`intro x hx` で共通部分の要素を受け取りましょう。"
    intro x hx
    Hint "`rcases hx with ⟨ha, hb⟩` で、`{x}` が `{A}` と `{B}` に入ることを取り出します。"
    rcases hx with ⟨ha, hb⟩
    Hint "仮定 `hb` が、今のゴール `{x} ∈ {B}` です。"
    exact hb

Conclusion "要素の所属を使って二つの方向を示し、部分集合の条件と共通部分の等号が同値だと証明しました。`rcases hx with ⟨ha, hb⟩` は共通部分への所属を二つの仮定に分け、`apply hAB` は `A ⊆ B` から `B` への所属を示すために使いました。"
