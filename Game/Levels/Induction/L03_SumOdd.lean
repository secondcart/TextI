import Game.Doc.Induction

open scoped BigOperators

set_option tactic.hygienic true

World "Induction"
Level 3
Title "最初の n 個の奇数の和を帰納法で示す"

Introduction "
### 和と平方の増え方
`2 * i + 1` は、`i` が0、1、2と増えるにつれて正の奇数1、3、5を順に表します。 `Finset.range n` は0以上 `n` 未満の添字を集めた有限集合です。 `∑ i ∈ Finset.range n, (2 * i + 1)` は、最初の `n` 個の正の奇数を足した値です。たとえば `n = 3` なら、左辺は1 + 3 + 5 = 9です。

第1問で習った数学的帰納法を使います。**基底**では空の和が0であることを確かめます。**帰納段階**では、最初の `k` 個の和が `k ^ 2` であると仮定し、そこに次の奇数 `2 * k + 1` を足して `(k + 1) ^ 2` になることを示します。

`Finset.sum_range_succ` は「新しく加わった最後の項」を有限和から取り出す定理です。`simp` は空の和などを簡単にできるタクティクです。`induction n` で二つのゴールに分け、帰納法の仮定がどのように書き換えに使われるか追ってみましょう。
"

/-- 最初の `n` 個の正の奇数の和が `n ^ 2` になることを示してください。 -/
Statement (n : ℕ) : (∑ i ∈ Finset.range n, (2 * i + 1)) = n ^ 2 := by
  Hint "`induction {n}` を実行して、基底と帰納段階に分けましょう。"
  induction n
  Hint "基底では和の項がなく、両辺とも0です。`simp` で、空の和や0の平方を簡約しましょう。"
  simp
  Hint "帰納段階の変数や仮定に `✝` が付くなど、そのまま参照できない場合は `rename_i k ih` で名前を付けましょう。既に名前を付けた場合は不要です。以下の名前は実際に付けた名前に合わせてください。`rw [Finset.sum_range_succ, ih]` を書きましょう。最後に加わる奇数を分け、前までの和を仮定の `k ^ 2` に置き換えます。"
  rename_i k ih
  rw [Finset.sum_range_succ, ih]
  Hint "残った等式は `k ^ 2 + (2 * k + 1) = (k + 1) ^ 2` です。`ring` で多項式を展開し、同じ形だと確かめましょう。"
  ring

NewTactic simp
NewTheorem Finset.sum_range_succ

Conclusion "
### 紙に書くとき
> n = 0 では空の和と0²はともに0である。最初の k 個の正の奇数の和が k² であると仮定する。次の奇数は 2k + 1 なので、k + 1 個の和は k² + 2k + 1 = (k + 1)² である。したがって帰納法により、任意の自然数 n について最初の n 個の奇数の和は n² である。

基底で出発点を示し、帰納段階で正しさを次の数に引き継ぎました。


基底では `Finset.range 0` に元がないので和は0（空和）です。帰納段階で新たに足す項が 2k+1 になる理由は、添字 k が新しく範囲に加わることです。
"
