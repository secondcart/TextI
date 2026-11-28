import Game.Doc.ProofPlanning

World "ProofPlanning"
Level 10
Title "共通因子を消せる条件を反例で確かめる"

Introduction "
### 仮定を外した主張
前に「共通の因子を消すための条件を確かめる」で共通因子 `a` が0でないという仮定を使い、積の等式から `b = c` を示しました。この問題では、その仮定を外した全称命題を否定します。

反例には、仮定の等式 `a * b = a * c` が成り立ち、結論の等式が成り立たないような実数 `a`、`b`、`c` を選びましょう。
"

/-- 実数 `a`、`b`、`c` について、`a * b = a * c` からいつでも `b = c` が従うという主張を否定してください。 -/
Statement :
    ¬ (∀ a b c : ℝ, a * b = a * c → b = c) := by
  intro h
  Hint (hidden := true) "共通因子にどの値を選べば、掛ける相手が違っていても二つの積が等しくなるでしょうか。"
  have hprod : (0 : ℝ) * 1 = 0 * 2 := by norm_num
  have hbad := h 0 1 2 hprod
  Hint (hidden := true) "選んだ値で全称命題を使った結果が `{hbad}` です。等式の両辺の値を調べてみましょう。"
  norm_num at hbad

Conclusion "共通因子が0だと、積が等しくても掛けた数が異なり得ることを反例で示しました。"
