import Game.Levels.Induction.L04_InductionStepAlone

World "Induction"
Level 5
Title "帰納段階が真でも基底が必要である"

Introduction "前問の P(k) = 10 ≤ k に対し、帰納段階が全ての k で成立することと、P が全ての自然数について成立するわけではないことを一つの連言で示します。基底 n=0 に注目しましょう。"

/-- 帰納段階が成立しても全称命題は偽である具体例を示してください。 -/
Statement : (∀ k : ℕ, 10 ≤ k → 10 ≤ k + 1) ∧ ¬ (∀ n : ℕ, 10 ≤ n) := by
  Hint "二つの主張を別々に示します。`constructor` を使いましょう。"
  constructor
  Hint "任意の k を受け取り、前問の名前付き定理を使いましょう。"
  intro k
  exact induction_threshold_step k
  Hint "否定を内側に移すと、10未満の自然数を一つ探す問題になります。"
  push Not
  use 0
  norm_num

Conclusion "帰納段階はすべての k で真ですが、P(0) は偽なので全称命題は成り立ちません。数学的帰納法には基底と帰納段階の両方が必要です。"
