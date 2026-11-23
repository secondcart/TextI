import Game.Doc.Induction

set_option tactic.hygienic true

World "Induction"
Level 7
Title "小さいすべての数を仮定する強い帰納法"

Introduction "
### 仮定として使える範囲
`P : ℕ → Prop` は、自然数を受け取ると命題を返します。通常の帰納法では `P k` から `P (k + 1)` を示します。強い帰納法では `P k` を示すとき、任意の `m < k` について `P m` を使えます。たとえば `k = 12` なら、`P 11` や `P 3`、`P 4` を仮定から取り出せます。

たとえば `12 = 3 * 4` と分けて素因数を探すとき、3や4についての主張が役立ちます。強い帰納法では、すぐ手前の11に加えて、そのような小さい数にも仮定を使えます。

この問題の仮定 `step` は、任意の `k` について、小さいすべての数で `P` が成り立てば `P k` が成り立つことを表します。`k = 0` についても `step` を使えます。このとき `m < 0` を満たす自然数はありません。
"

/-- 強い帰納法の段階 `step` から、すべての自然数について `P` が成り立つことを示してください。 -/
Statement (P : ℕ → Prop)
    (step : ∀ n, (∀ m, m < n → P m) → P n) :
    ∀ n, P n := by
  Hint "まず `intro n` で、任意の自然数 `n` を受け取りましょう。"
  intro n
  Hint "`induction {n} using Nat.strong_induction_on` で、強い帰納法の定理を使って帰納段階に進みましょう。"
  induction n using Nat.strong_induction_on
  Hint "`rename_i k ih` で自然数と帰納法の仮定に名前をつけます。`ih` は `∀ m, m < k → P m` です。`exact {step} k ih` で、この仮定を `step` に渡しましょう。"
  rename_i k ih
  exact step k ih

NewTheorem Nat.strong_induction_on

Conclusion "次に示す数より小さいすべての数についての仮定を `step` に渡し、強い帰納法で結論を得ました。"
