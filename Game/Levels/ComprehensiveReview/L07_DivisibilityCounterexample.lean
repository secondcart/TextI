import Game.Doc.ProofPlanning

World "ComprehensiveReview"
Level 8
Title "和が割り切れるときの主張に反例を作る"

Introduction "
`a ∣ b + c` は和 `b + c` が `a` で割り切れるという意味です。そのとき `b` と `c` のどちらかも必ず `a` で割り切れる、という主張を調べます。

反例を作るには、和が条件を満たし、足す前の二つの数はどちらも条件を満たさないように選びます。
"

/-- 和が割り切れても、足す前の二つの数はどちらも割り切れないことがあると示してください。 -/
Statement : ¬ (∀ a b c : ℕ, a ∣ b + c → a ∣ b ∨ a ∣ c) := by
  Hint (hidden := true) "同じ数を二つ足して、割る数のちょうど1倍になる例を考えましょう。"
  intro h
  have hsum : (2 : ℕ) ∣ 1 + 1 := by norm_num
  have hbad := h 2 1 1 hsum
  norm_num at hbad

Conclusion "1 + 1 は2で割り切れますが、二つの1はどちらも2で割り切れません。この一例で全称命題を否定しました。"
