import Game.Doc.ProofPlanning

-- Flat Proof: allow one-step auxiliary goals in both Statement and Runner.
set_option linter.oldObtain false

World "ProofPlanning"
Level 10
Title "共通因子を消せる条件を反例で確かめる"

Introduction "
### 仮定を外した主張
第7問「共通の因子を消すための条件を確かめる」で共通因子 `a` が0でないという仮定を使い、積の等式から `b = c` を示しました。この問題では、その仮定を外した全称命題を否定します。

反例には、仮定の等式 `a * b = a * c` が成り立ち、結論の等式が成り立たないような実数 `a`、`b`、`c` を選びましょう。
"

/-- 実数 `a`、`b`、`c` について、`a * b = a * c` からいつでも `b = c` が従うという主張を否定してください。 -/
Statement :
    ¬ (∀ a b c : ℝ, a * b = a * c → b = c) := by
  intro h
  Hint (hidden := true) "共通因子にどの値を選べば、掛ける相手が違っていても二つの積が等しくなるでしょうか。"
  obtain hprod : (0 : ℝ) * 1 = 0 * 2
  norm_num
  have hbad : (1 : ℝ) = 2 := h 0 1 2 hprod
  Hint (hidden := true) "選んだ値で全称命題を使った結果が `{hbad}` です。等式の両辺の値を調べてみましょう。"
  norm_num at hbad

Conclusion "共通因子が0だと、積が等しくても掛けた数が異なり得ることを反例で示しました。

反例は a=0、b=1、c=2 です。0×1=0×2 ですが 1≠2 です。全称命題を仮定してこれらの値を代入すると、`hbad : (1 : ℝ) = 2` という偽の等式が得られます。`norm_num at hbad` はこの等式が成り立たないことを計算で確かめ、矛盾を示します。

### 第7問との比較
第7問では a≠0 があったので a=0 の場合を排除できました。今回はその仮定がないため、反例が存在します。定理を使うときは結論だけではなく仮定を確かめる必要があります。"
