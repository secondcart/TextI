import Game.Doc.Induction

set_option tactic.hygienic true

World "Induction"
Level 11
Title "4以上で2の累乗と2乗を比べる"

Introduction "
### 開始する番号を決める
前の問題で、3では不等式が成り立たないことを確認しました。`hn : 4 ≤ n` は、自然数 `n` が4以上であるという仮定です。ここから `n ^ 2 ≤ 2 ^ n` を示します。

4から始める帰納法では、基底として `n = 4` を確かめます。帰納段階では `4 ≤ k` と、`k` に対する不等式を使い、`k + 1` に対する不等式を示します。`Nat.le_induction` は下限から始める帰納法です。第6問で使った `pow_succ` は累乗の指数を一つ増やす定理ですが、今回は `(k + 1) ^ 2` と `2 ^ (k + 1)` という二つの累乗があります。後者だけを書き換えるために `rw [pow_succ (2 : ℕ) k]` と対象を指定します。

帰納段階で必要な `(k + 1) ^ 2 ≤ 2 * k ^ 2` は `k ≥ 4` から従います。実際、`k² ≥ 4k` と `k ≥ 4` を使うと `k² ≥ 2k + 1` が分かり、両辺に `k²` を足せば示せます。
"

/-- `4 ≤ n` を満たす自然数 `n` について、`n ^ 2 ≤ 2 ^ n` を示してください。 -/
Statement (n : ℕ) (hn : 4 ≤ n) : n ^ 2 ≤ 2 ^ n := by
  Hint (hidden := true) "下限 `hn` を使って4から帰納法を始められます。Theorems の `Nat.le_induction` の説明を読んでみましょう。"
  induction n, hn using Nat.le_induction
  · Hint (hidden := true) "基底では左右とも具体的な自然数です。4の2乗と2の4乗を計算してみましょう。"
    norm_num
  · Hint (hidden := true) "帰納段階の自然数、下限、帰納法の仮定に名前をつけると使いやすくなります。右辺の指数が一つ増えた式を2倍の形に書くと、帰納法の仮定と結びつきます。"
    rename_i k hk ih
    rw [pow_succ (2 : ℕ) k]
    Hint (hidden := true) "`hk : 4 ≤ k` の両辺に `k` を掛けると `k * 4 ≤ k * k` です。`have hmul` でこの不等式を独立に示しましょう。"
    have hmul : k * 4 ≤ k * k := by
      apply Nat.mul_le_mul_left
      exact hk
    Hint (hidden := true) "`hmul` と `hk` から `(k + 1) ^ 2 ≤ 2 * k ^ 2` が従います。`nlinarith` を使いましょう。"
    have h : (k + 1) ^ 2 ≤ 2 * k ^ 2 := by
      nlinarith [hmul, hk]
    Hint (hidden := true) "帰納法の仮定 `ih` の両辺を2倍すると、今示した `h` とつなぐための不等式が得られます。"
    omega

NewTheorem Nat.le_induction Nat.mul_le_mul_left

Conclusion "4を基底として、`k ≥ 4` と帰納法の仮定を使いました。特に `hmul : 4k ≤ k²` を先に証明してから `(k + 1)² ≤ 2k²` につなげています。`rw [pow_succ (2 : ℕ) k]` と明示したのは、左辺の平方ではなく右辺の `2 ^ (k + 1)` を展開するためです。

最後の `omega` は `h : (k+1)^2 ≤ 2*k^2` と、帰納法の仮定 `ih : k^2 ≤ 2^k` をつなぐ計算です。どちらの不等式も必要な理由を説明してみましょう。
"
