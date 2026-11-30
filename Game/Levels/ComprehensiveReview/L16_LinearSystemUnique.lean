import Game.Doc.ProofPlanning

-- Flat Proof: allow one-step auxiliary goals in both Statement and Runner.
set_option linter.oldObtain false

World "ComprehensiveReview"
Level 16
Title "連立一次方程式の一般の一意解を示す"

Introduction "
実数 `a` と `b` を右辺に持つ二つの方程式 `x + y = a`、`2 * x - y = b` を考えます。`ℝ × ℝ` は実数二つの組の型で、`p.1` と `p.2` はその成分です。

`∃!` は、条件を満たす組がただ一つ存在するという意味です。二つの式を組み合わせて候補を求め、任意の解がその候補と一致することを示しましょう。

候補を計算しただけでは存在性の証明は終わりません。存在性では選んだ組が二つの式を満たすことを実際に確認します。一意性では条件を満たす任意の組が、その候補と一致することを示します。`refine` で候補を選んだ後の二つのゴールを読み分けましょう。
"

/-- 任意の実数 `a`、`b` に対し、二つの方程式をともに満たす実数の組がただ一つあると示してください。 -/
Statement (a b : ℝ) : ∃! p : ℝ × ℝ, p.1 + p.2 = a ∧ 2 * p.1 - p.2 = b := by
  Hint (hidden := true) "二つの等式を足すと第2成分が消えます。第1成分を `a` と `b` で表し、その式を代入して第2成分も表しましょう。"
  refine ⟨((a + b) / 3, (2 * a - b) / 3), ?_, ?_⟩
  constructor
  linarith
  linarith
  intro p hp
  Hint (hidden := true) "任意の解を成分に分け、二つの式から各成分が候補の値に等しいと示しましょう。"
  rcases p with ⟨x, y⟩
  rcases hp with ⟨h₁, h₂⟩
  obtain hx : x = (a + b) / 3
  linarith only [h₁, h₂]
  obtain hy : y = (2 * a - b) / 3
  linarith only [h₁, h₂]
  rw [hx, hy]

Conclusion "
紙では、二式を足して 3x=a+b を得ます。その値を一式目に戻すと y=(2a−b)/3 です。候補を代入して二つの式を満たすことを確かめたのが存在性の証明です。任意の解について同じ計算で候補と一致することを示したのが一意性の証明です。

全16問を終えました。各問題で用いた定義、仮定、結論、証明方法を一つずつ振り返り、特に自力で再現しにくい証明はもう一度読んでみましょう。


### 最後の理解確認
二つの成分がそれぞれ等しいので組全体が等しくなります。`rw [hx, hy]` がその計算を行います。仮に `ℝ × ℝ` の組を一つの実数と取り違えたら、どの型の不一致が起こるでしょうか。候補の代入と任意の解の一致を、紙で別々に再現してください。
"
