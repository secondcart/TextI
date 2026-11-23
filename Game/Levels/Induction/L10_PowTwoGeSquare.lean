import Game.Doc.Induction

set_option tactic.hygienic true

World "Induction"
Level 10
Title "4以上で2の累乗と2乗を比べる"

Introduction "
### 開始する番号を決める
前の問題で、3では不等式が成り立たないことを確認しました。`hn : 4 ≤ n` は、自然数 `n` が4以上であるという仮定です。ここから `n ^ 2 ≤ 2 ^ n` を示します。

4から始める帰納法では、基底として `n = 4` を確かめます。帰納段階では `4 ≤ k` と、`k` に対する不等式を使い、`k + 1` に対する不等式を示します。下限から始める帰納法の定理を Theorems で探し、第6問で指数を一つ増やしたときの考え方を振り返りましょう。
"

/-- `4 ≤ n` を満たす自然数 `n` について、`n ^ 2 ≤ 2 ^ n` を示してください。 -/
Statement (n : ℕ) (hn : 4 ≤ n) : n ^ 2 ≤ 2 ^ n := by
  Hint (hidden := true) "下限 `{hn}` を使って4から帰納法を始められます。Theorems の `Nat.le_induction` の説明を読んでみましょう。"
  induction n, hn using Nat.le_induction
  · Hint (hidden := true) "基底では左右とも具体的な自然数です。4の2乗と2の4乗を計算してみましょう。"
    norm_num
  · Hint (hidden := true) "帰納段階の自然数、下限、帰納法の仮定に名前をつけると使いやすくなります。右辺の指数が一つ増えた式を2倍の形に書くと、帰納法の仮定と結びつきます。"
    rename_i k hk ih
    rw [pow_succ (2 : ℕ) k]
    Hint (hidden := true) "`{hk}` の両辺に `{k}` を掛けると、`{k} ^ 2` に下限が得られます。`({k} + 1) ^ 2` を展開し、この下限を使って `2 * {k} ^ 2` 以下だと示せるか考えましょう。"
    have h : (k + 1) ^ 2 ≤ 2 * k ^ 2 := by
      nlinarith [Nat.mul_le_mul_left k hk]
    Hint (hidden := true) "帰納法の仮定 `{ih}` の両辺を2倍すると、今示した `{h}` とつなぐための不等式が得られます。"
    omega

NewTheorem Nat.le_induction Nat.mul_le_mul_left

Conclusion "4を基底にして、`k` で成り立つ不等式から `k + 1` の不等式を導きました。"
