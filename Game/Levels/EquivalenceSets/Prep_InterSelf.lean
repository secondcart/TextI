import Game.Doc.EquivalenceSets

World "EquivalenceSets"
Level 5
Title "集合の等しさを要素ごとに示す"

Introduction "
### 二つの集合が等しいとは
集合 A と B が等しいとは、どの元についても、A に属することと B に属することが同値であることです。この考え方を集合の外延性と呼びます。集合の等号 `A = B` がゴールのとき、`ext x` は任意の元 `x` を取り、ゴールを `x ∈ A ↔ x ∈ B` に変えます。ここからは、前の問題で学んだ二方向の含意を示す方法が使えます。

今回は `A ∩ A = A` を示します。左から右へは、共通部分に属するなら A に属します。右から左へは、A に属するという一つの証明を二度使って、共通部分への所属を示せます。第4回の包含の練習と、第7回の同値の証明を組み合わせましょう。
"

/-- A と A 自身の共通部分は A に等しいと示してください。 -/
Statement {α : Type*} (A : Set α) : A ∩ A = A := by
  Hint "`ext x` で、集合の等号を任意の要素の所属の同値に変えます。"
  ext x
  Hint "`constructor` で二方向の含意に分けます。"
  constructor
  intro hx
  Hint "共通部分への所属を `rcases {hx} with ⟨ha, hb⟩` で分け、片方を `exact ha` で使いましょう。"
  rcases hx with ⟨ha, hb⟩
  exact ha
  intro ha
  Hint "共通部分への所属は二つの条件です。`constructor` で分け、各方向ではなく各条件を `exact ha` で示します。"
  constructor
  exact ha
  exact ha

NewTactic ext

Conclusion "任意の元について両方向の所属を示したので、集合は等しいと分かります。同値を二方向に分ける `constructor` と、共通部分への所属を二条件に分ける `constructor` を区別しましょう。

次の第6問では、今回学んだ `ext x` と同値の証明を使い、共通部分と和集合の分配法則を証明します。集合の等しさを任意の元の所属に戻すという考え方は、ほかの集合の等式を示す際にも役立ちます。"
