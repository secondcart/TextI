import Game.Levels.ComprehensiveReview.L02_SquareModFour

World "ComprehensiveReview"
Level 10
Title "二つの平方の和の余りを調べる"

Introduction "二つの自然数の平方を足した数について、4で割った余りが3になることはあるでしょうか。これまでに証明した結果を使って考えましょう。"

/-- 二つの自然数の平方の和を4で割った余りは3にならないと示してください。 -/
Statement (x y : ℕ) : (x ^ 2 + y ^ 2) % 4 ≠ 3 := by
  Hint (hidden := true) (strict := true) "第2問の結果をどの数に適用できるでしょうか。"
  Hint (hidden := true) (strict := true) "まず一方の平方の余りを制限します。"
  Hint (hidden := true) (strict := true) "`have hx : {x} ^ 2 % 4 = 0 ∨ {x} ^ 2 % 4 = 1 := by exact square_mod_four {x}` と書けます。"
  have hx : x ^ 2 % 4 = 0 ∨ x ^ 2 % 4 = 1 := by exact square_mod_four x
  Hint (hidden := true) (strict := true) "もう一方の平方についても同じ制限を得られますか。"
  Hint (hidden := true) (strict := true) "`have hy : {y} ^ 2 % 4 = 0 ∨ {y} ^ 2 % 4 = 1 := by exact square_mod_four {y}` と書けます。"
  have hy : y ^ 2 % 4 = 0 ∨ y ^ 2 % 4 = 1 := by exact square_mod_four y
  Hint (hidden := true) (strict := true) "それぞれの余りは0か1です。四つの組合せを場合分けして確認する方法も、`omega` に任せる方法も考えられます。"
  rcases hx with hx0 | hx1
  rcases hy with hy0 | hy1
  omega
  omega
  Hint (hidden := true) (strict := true) "もう一方の x の余りの場合でも、y の余りは0か1です。"
  rcases hy with hy0 | hy1
  omega
  omega

Conclusion "第2問を二つの自然数に適用しました。余りの組は (0,0)、(0,1)、(1,0)、(1,1) で、和の余りは0、1、1、2です。既習の一変数の定理を組み合わせて、二変数についての新しい結果を得ました。"
