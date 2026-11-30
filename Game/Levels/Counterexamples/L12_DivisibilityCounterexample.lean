import Game.Doc.Counterexamples

-- Flat Proof: allow one-step auxiliary goals in both Statement and Runner.
set_option linter.oldObtain false

World "Counterexamples"
Level 12
Title "積を割り切る数についての反例"

Introduction "
### 積の整除性
`a ∣ b * c` は、`b` と `c` の積が `a` で割り切れるという仮定です。結論 `a ∣ b ∨ a ∣ c` は、`b` と `c` の少なくとも一方が `a` で割り切れるという意味です。

反例では、積は割り切れます。そのうえで、二つの因子がどちらも `a` で割り切れないように、自然数 `a`、`b`、`c` を選びましょう。
"

/-- `a` が `b * c` を割り切っても、`b` も `c` も割り切れない場合があることを示してください。 -/
Statement :
    ¬ (∀ a b c : ℕ, a ∣ b * c → a ∣ b ∨ a ∣ c) := by
  intro h
  Hint (hidden := true) "小さい合成数を二つの因子の積に分けてみましょう。各因子が積より小さいとき、その積で各因子を割り切れるでしょうか。"
  obtain hbc : 6 ∣ (2 : ℕ) * 3
  norm_num
  obtain hbad : (6 : ℕ) ∣ 2 ∨ (6 : ℕ) ∣ 3
  apply h
  exact hbc
  Hint (hidden := true) "仮定 `hbad` にある二つの割り切りは、具体的な値を使った命題です。それぞれを計算で確かめましょう。"
  norm_num at hbad

Conclusion "積を割り切る数を選び、二つの因子はどちらも割り切れないことを確かめました。"
