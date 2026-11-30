import Game.Doc.ProofPlanning

-- Flat Proof: allow one-step auxiliary goals in both Statement and Runner.
set_option linter.oldObtain false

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
  obtain hsum : (2 : ℕ) ∣ 1 + 1
  norm_num
  have hbad := h 2 1 1 hsum
  norm_num at hbad

Conclusion "
1+1は2で割り切れますが、二つの1はどちらも2で割り切れません。全称命題を仮定して a=2, b=c=1 を代入し、和が割り切れる証明を渡すと、hbad は「2が1を割る、または2が1を割る」という偽の命題になります。仮定を満たす具体例と結論が偽になることの両方を確認して、全称命題を否定しました。第7問とは仮定が異なることにも注意しましょう。
"
