import Game.Doc.Counterexamples
import Game.Mathlib.ContradictionIrrationality

-- Flat Proof: allow one-step auxiliary goals in both Statement and Runner.
set_option linter.oldObtain false

World "Counterexamples"
Level 3
Title "いくつかの値で確かめた範囲を読む"

Introduction "
### 有限個の確認と全称命題
> **議論**　n = 1, 2, 3, 4 で n² + n + 41 が素数だった。だから、すべての自然数でこの式は素数になる。

この計算で確かめた範囲は `1 ≤ n → n ≤ 4 → …` と書けます。まず1から4までの値を確かめ、次の問題で範囲の外にある値を調べます。
"

/-- 1から4までの自然数について、式の値が素数になることを確かめてください。 -/
Statement : ∀ n : ℕ, 1 ≤ n → n ≤ 4 → Nat.Prime (n ^ 2 + n + 41) := by
  Hint "`intro n hlo hhi` で自然数と範囲の二つの条件を受け取ります。"
  intro n hlo hhi
  Hint "この範囲にある自然数は四つです。各タクティクを1行ずつ入力し、ゴールの変化を確認しましょう。

```lean
obtain hc : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4
omega
```"
  obtain hc : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4
  omega
  Hint "`rcases hc with h | h | h | h` で、`n = 1`、`n = 2`、`n = 3`、`n = 4` の四つに場合分けします。各場合で `rw [h]` として具体的な自然数に書き換え、`decide` で素数性を計算します。"
  rcases hc with h | h | h | h
  rw [h]
  decide
  rw [h]
  decide
  rw [h]
  decide
  rw [h]
  decide

NewTactic decide

Conclusion "四つの場合をすべて調べました。全称命題を示すには、1より小さい値や4より大きい値についても根拠が必要です。"
