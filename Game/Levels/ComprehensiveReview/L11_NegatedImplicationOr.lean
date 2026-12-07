import Game.Doc.ProofPlanning

World "ComprehensiveReview"
Level 11
Title "結論が選言である含意の否定を調べる"

Introduction "P, Q, R は任意の命題です。P ならば Q または R という主張が偽になる条件を、同値命題として証明しましょう。"

/-- 含意の否定と三つの条件の連言が同値であることを示してください。 -/
Statement (P Q R : Prop) : ¬ (P → Q ∨ R) ↔ P ∧ ¬ Q ∧ ¬ R := by
  Hint (hidden := true) (strict := true) "既習の含意の否定と選言の否定を組み合わせられます。左右の向きに必要な仮定を考えましょう。"
  constructor
  intro h
  constructor
  by_contra hnp
  apply h
  intro hp
  contradiction
  Hint (hidden := true) (strict := true) "残りは Q の否定と R の否定です。それぞれを仮定すると P → Q ∨ R が成り立つことを考えましょう。"
  constructor
  intro hq
  apply h
  intro hp
  left
  exact hq
  intro hr
  apply h
  intro hp
  right
  exact hr
  Hint (hidden := true) (strict := true) "逆方向では三つの条件を取り出し、含意を仮定して選言を導きます。"
  intro h
  rcases h with ⟨hp, hnq, hnr⟩
  intro himp
  Hint (hidden := true) (strict := true) "P が成立し、P なら Q または R が成立するという仮定から何が分かりますか。"
  Hint (hidden := true) (strict := true) "`have hqr : {Q} ∨ {R} := by exact {himp} {hp}` と書けます。"
  have hqr : Q ∨ R := by exact himp hp
  rcases hqr with hq | hr
  contradiction
  contradiction

Conclusion "順方向では P が偽でも Q または R が真でも元の含意が成り立ってしまうことを利用しました。逆方向では選言のどちらの場合も矛盾します。第2回・第6回の論理法則を組み合わせた証明です。"
