import Game.Doc.ProofPlanning

World "ComprehensiveReview"
Level 1
Title "和が偶数なら差も偶数になる"

Introduction "整数 a と b の和が偶数であると仮定します。その差について何が言えるか、定義と式変形から証明しましょう。"

/-- 二つの整数の和が偶数ならば、その差も偶数であることを示してください。 -/
Statement (a b : ℤ) (h : IsEven (a + b)) : IsEven (a - b) := by
  Hint (hidden := true) (strict := true) "和と差の違いは何でしょうか。偶数の定義から証人を取り出して考えてみましょう。"
  rcases h with ⟨k, hk⟩
  Hint (hidden := true) (strict := true) "和を利用するには差をどのように表し直せばよいでしょうか。"
  Hint (hidden := true) (strict := true) "差を和で表します。`have hid : {a} - {b} = ({a} + {b}) - 2 * {b} := by ring` と書けます。"
  have hid : a - b = (a + b) - 2 * b := by ring
  Hint (hidden := true) (strict := true) "差は 2k−2b です。2をくくった残りを証人にしましょう。"
  use k - b
  rw [hid, hk]
  ring

Conclusion "和が 2k なら差は 2k−2b=2(k−b) です。既習の偶数の定義を使い、和から差へ情報を移しました。"
