import Game.Doc.ProofPlanning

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
  have ha : 4 ∣ (12 : ℕ) := by norm_num
  have hb : 6 ∣ (12 : ℕ) := by norm_num
  have hbad := h 4 6 12 (by norm_num) (by norm_num) ha hb
  norm_num at hbad

Conclusion "12は4と6で割り切れます。積の24で割り切れないので、この例は主張の反例です。"
