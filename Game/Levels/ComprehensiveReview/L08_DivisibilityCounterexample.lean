import Game.Doc.ProofPlanning


World "ComprehensiveReview"
Level 8
Title "和が割り切れるときの主張に反例を作る"

Introduction "和が a で割り切れるなら、二つの項の少なくとも一方も a で割り切れる、という主張を調べます。否定命題を証明するために、どのような例が必要か考えましょう。"

/-- 和が割り切れても、足す前の二つの数はどちらも割り切れないことがあると示してください。 -/
Statement : ¬ (∀ a b c : ℕ, a ∣ b + c → a ∣ b ∨ a ∣ c) := by
  Hint (hidden := true) "同じ数を二つ足して、割る数のちょうど1倍になる例を考えましょう。"
  intro h
  Hint (hidden := true) (strict := true) "次に必要な補助命題を証明します。`have hsum : (2 : ℕ) ∣ 1 + 1 := by norm_num` と入力しましょう。名前は自由に付けられます。"
  have hsum : (2 : ℕ) ∣ 1 + 1 := by norm_num
  Hint (hidden := true) (strict := true) "次に必要な補助命題を証明します。`have hbad : (2 : ℕ) ∣ 1 ∨ (2 : ℕ) ∣ 1 := by exact {h} 2 1 1 {hsum}` と入力しましょう。名前は自由に付けられます。"
  have hbad : (2 : ℕ) ∣ 1 ∨ (2 : ℕ) ∣ 1 := by exact h 2 1 1 hsum
  Hint (hidden := true) (strict := true) "現在のゴールと仮定を確認し、`norm_num at {hbad}` で示しましょう。"
  norm_num at hbad

Conclusion "
1+1は2で割り切れますが、二つの1はどちらも2で割り切れません。全称命題を仮定して a=2, b=c=1 を代入し、和が割り切れる証明を渡すと、hbad は「2が1を割る、または2が1を割る」という偽の命題になります。仮定を満たす具体例と結論が偽になることの両方を確認して、全称命題を否定しました。第7問とは仮定が異なることにも注意しましょう。
"
