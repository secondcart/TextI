import Game.Doc.Induction

set_option tactic.hygienic true

World "Induction"
Level 8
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
  Hint (strict := true) "まず `intro n` で、任意の自然数 `n` を受け取りましょう。"
  intro n
  Hint (strict := true) "`induction n using Nat.strong_induction_on` で、強い帰納法を適用しましょう。変数に別の名前を付けた場合は、その名前を使ってください。"
  induction n using Nat.strong_induction_on
  Hint (strict := true) "強い帰納法を適用しました。帰納段階の変数や帰納法の仮定に `✝` が付いていて参照できない場合は、`rename_i k ih` で名前を付けましょう。既に名前を付けている場合は不要です。`apply step` で、現在の数より小さいすべての自然数について `P` が成り立つことを示すゴールに変えましょう。"
  rename_i k ih
  apply step
  Hint (strict := true) "現在のゴールは帰納法の仮定と一致しています。`exact ih` で証明を完了しましょう。別の名前を付けた場合は、実際の帰納法の仮定の名前を使ってください。"
  exact ih

NewTheorem Nat.strong_induction_on

Conclusion "`apply step` によってゴールを `P k` から `∀ m, m < k → P m` へ変え、帰納法の仮定 `ih` で閉じました。通常の帰納法のように直前の数だけではなく、`k` より小さいすべての数が使える点が強い帰納法の特徴です。

k=0 のとき m<0 を満たす自然数 m はありません。したがって「すべての m<0 で P m」という前提は空虚に成立し、step が P 0 を与えます。強い帰納法にも基底に当たる根拠があります。
"
