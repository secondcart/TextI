import Game.Levels.ComprehensiveReview.L02_SquareModThreeNeTwo

World "ComprehensiveReview"
Level 10
Title "余りの性質を使って方程式に解がないことを示す"

Introduction "自然数 n が n²=3n+2 を満たすことはあるでしょうか。これまでに証明した結果を使えないか考えてみましょう。"

/-- 自然数 n に対し n²=3n+2 が成立しないことを示してください。 -/
Statement (n : ℕ) : n ^ 2 ≠ 3 * n + 2 := by
  Hint (hidden := true) "等式を仮定したとき、平方を3で割った余りはどうなるでしょうか。"
  intro h
  Hint (hidden := true) (strict := true) "`have hr : {n} ^ 2 % 3 = 2 := by rw [{h}]; omega` と書けます。"
  have hr : n ^ 2 % 3 = 2 := by rw [h]; omega
  Hint (hidden := true) "第2問の結果を使うと平方の余りが2になることは否定できます。"
  apply square_mod_three_ne_two n
  exact hr

Conclusion "右辺を3で割ると余りが2ですが、平方にはその余りがありません。前に証明した定理を別の方程式の解の不存在に利用しました。"
