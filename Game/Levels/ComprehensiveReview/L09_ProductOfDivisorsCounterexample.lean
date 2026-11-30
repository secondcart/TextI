import Game.Doc.ProofPlanning

-- Flat Proof: allow one-step auxiliary goals in both Statement and Runner.
set_option linter.oldObtain false

World "ComprehensiveReview"
Level 9
Title "二つの約数の積が割り切れるか調べる"

Introduction "
`a` と `b` がともに `c` を割り切るとき、`a * b` も `c` を割り切るとは限りません。二つの約数に共通の因子がある場合を調べ、具体的な値で示しましょう。
"

/-- 自然数 `a` と `b` がともに `c` を割り切っても、その積で割り切れるとは限らないと示してください。 -/
Statement : ¬ (∀ a b c : ℕ, 1 < a → 1 < b → a ∣ c → b ∣ c → (a * b) ∣ c) := by
  Hint (hidden := true) "両方で割り切れる小さな値を選び、二つの約数の積と比べましょう。"
  intro h
  obtain ha : 4 ∣ (12 : ℕ)
  norm_num
  obtain hb : 6 ∣ (12 : ℕ)
  norm_num
  obtain h4 : 1 < (4 : ℕ)
  norm_num
  obtain h6 : 1 < (6 : ℕ)
  norm_num
  have hbad := h 4 6 12 h4 h6 ha hb
  norm_num at hbad

Conclusion "
12は4と6で割り切れますが、積の24では割り切れません。すべての仮定を満たし、結論が偽になる例です。4と6には共通の因子2があります。もし a と b が互いに素なら、a と b がともに c を割り切るとき ab も c を割り切るという定理が成り立ちます（ここでは証明しません）。反例を見つけた後は、どの仮定を追加すると命題が正しくなるかも考えてみましょう。
"
