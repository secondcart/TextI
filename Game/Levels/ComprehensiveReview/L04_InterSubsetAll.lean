import Game.Doc.ProofPlanning

World "ComprehensiveReview"
Level 4
Title "共通部分の包含から元の集合の包含を調べる"

Introduction "二つの集合 A, B について、A が B に含まれることと、任意の集合 C との共通部分で包含が成り立つことの関係を証明しましょう。"

/-- A ⊆ B と、任意の C について A ∩ C ⊆ B ∩ C が成り立つことの同値を示してください。 -/
Statement {α : Type*} (A B : Set α) :
    A ⊆ B ↔ ∀ C : Set α, A ∩ C ⊆ B ∩ C := by
  Hint (hidden := true) (strict := true) "同値命題の二方向を考えます。順方向では包含の仮定をどの所属に適用できるでしょうか。"
  constructor
  intro h C x hx
  rcases hx with ⟨ha, hc⟩
  Hint (hidden := true) (strict := true) "右辺の共通部分に属するにはどの二条件が必要ですか。"
  constructor
  Hint (hidden := true) (strict := true) "A から B への包含を、A への所属の証明に適用します。"
  exact h ha
  Hint (hidden := true) (strict := true) "C への所属は既に仮定から得ています。"
  exact hc
  Hint (hidden := true) (strict := true) "逆方向では C を自由に選べます。A の要素は A ∩ A に属することに注目しましょう。"
  intro h x hx
  Hint (hidden := true) (strict := true) "C に A を選ぶために、まず x が A ∩ A に属することを確かめましょう。"
  Hint (hidden := true) (strict := true) "`have ha : {x} ∈ {A} ∩ {A} := by exact ⟨{hx}, {hx}⟩` と書けます。"
  have ha : x ∈ A ∩ A := by exact ⟨hx, hx⟩
  Hint (hidden := true) (strict := true) "全称量化された集合をどう選ぶと、B への所属を取り出せますか。"
  Hint (hidden := true) (strict := true) "全称命題を C=A に適用して `have hb : {x} ∈ {B} ∩ {A} := by exact {h} {A} {ha}` を示しましょう。"
  have hb : x ∈ B ∩ A := by exact h A ha
  exact hb.1

Conclusion "順方向では A の要素を B の要素に移しました。逆方向では任意の C という条件を C=A に具体化しました。集合の包含と全称命題の利用を一つの証明で組み合わせています。"
