import Game.Doc.Induction

/--
**Leanでの定理名：** `induction_threshold_step`

### 数学的な意味

自然数 k が10以上なら k+1 も10以上です。

### 使用例

```lean
exact induction_threshold_step k hk
```
-/
TheoremDoc induction_threshold_step as "10以上なら次の自然数も10以上（induction_threshold_step）"

World "Induction"
Level 4
Title "帰納段階の含意だけを調べる"

Introduction "P(k) を 10 ≤ k とします。10以上の自然数の次の自然数も10以上です。この仮定を満たす k は実際に存在します。帰納段階だけを証明しましょう。"

/-- 10 ≤ k なら 10 ≤ k + 1 を示してください。 -/
Statement induction_threshold_step (k : ℕ) : 10 ≤ k → 10 ≤ k + 1 := by
  Hint "`intro hk` で帰納段階の仮定を受け取ります。"
  intro hk
  Hint "10 ≤ k と k ≤ k+1 をつなぎます。`omega` で示せます。"
  omega

Conclusion "帰納段階が真であることを示しました。k=10 など仮定が真になる値もあります。次の問題で、これだけでは全称命題を証明できない理由を調べます。"
