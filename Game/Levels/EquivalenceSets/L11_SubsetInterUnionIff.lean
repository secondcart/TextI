import Game.Doc.EquivalenceSets


World "EquivalenceSets"
Level 10
Title "集合に関する三つの条件を一周してつなぐ"

Introduction "
同じ集合 `A` と `B` について、三つの条件を考えます。

1. `A ⊆ B`
2. `A ∩ B = A`
3. `A ∪ B = B`

(1) → (2)、(2) → (3)、(3) → (1) を示して一周できるようにしましょう。この三本の矢印があれば、例えば (2) から (1) へも (3) を経由して進めます。こうして三つの条件すべてが同値になります。それぞれの含意では、ある要素がどの集合に入るか考えましょう。
"

/-- 包含、共通部分の等号、和集合の等号を結ぶ三本の矢印を証明してください。 -/
Statement {α : Type*} (A B : Set α) :
    (A ⊆ B → A ∩ B = A) ∧
    (A ∩ B = A → A ∪ B = B) ∧
    (A ∪ B = B → A ⊆ B) := by
  Hint (hidden := true) "最初の矢印では、`{A}` の要素がすべて `{B}` に入ると仮定します。共通部分に入る条件と `{A}` に入る条件を、任意の要素について比べましょう。"
  constructor
  intro h
  ext x
  constructor
  intro hx
  rcases hx with ⟨ha, hb⟩
  exact ha
  intro hx
  Hint (hidden := true) "今の方向では A の元が共通部分にも属することを示します。A への所属は既知なので、仮定の包含を使って B への所属を示しましょう。"
  constructor
  exact hx
  apply h
  exact hx
  constructor
  intro h
  Hint (hidden := true) "共通部分が `{A}` と等しいとき、`{A}` の要素は `{B}` にも入ります。和集合を左右のどちらかに属するという条件で読んでみましょう。"
  apply Set.Subset.antisymm
  intro x hx
  rcases hx with ha | hb
  rw [← h] at ha
  rcases ha with ⟨hA, hB⟩
  exact hB
  exact hb
  intro x hx
  Hint (hidden := true) "逆の包含です。B の任意の元が和集合に属することを、和集合の右側の条件で示しましょう。"
  right
  exact hx
  intro h
  intro x hx
  Hint (hidden := true) (strict := true) "`{x}` は `{A}` の要素です。和集合の要素でもあることを示し、和集合と `{B}` の等号を使いましょう。補助命題は証明と一緒に入力します。`have hu : {x} ∈ {A} ∪ {B} := by left; exact {hx}` と書きましょう。完了すると名前の付いた事実を元のゴールで利用できます。"
  have hu : x ∈ A ∪ B := by left; exact hx
  Hint (hidden := true) (strict := true) "手元の等式や定理を使って書き換えましょう。`rw [{h}] at {hu}` と入力します。"
  rw [h] at hu
  exact hu

Conclusion "
(1) → (2) → (3) → (1) の順につながりました。どの条件から始めても残りの二つへ進めるので、三条件のうち一つが成り立てば、すべて成り立ちます。今回も、共通部分は `rcases` と `constructor`、和集合は `left` と `right` で扱えます。

### 紙に書くとき
> (2) が成り立つとする。和集合の任意の要素は A または B に属する。A に属するときは A ∩ B = A より共通部分にも属するので、B に属する。B に属するときも B の要素である。よって A ∪ B ⊆ B である。B の要素は和集合に属するから逆の包含も成り立ち、A ∪ B = B である。
"
