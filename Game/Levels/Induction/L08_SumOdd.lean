import Game.Doc.Induction

open scoped BigOperators

set_option tactic.hygienic true

World "Induction"
Level 1
Title "最初の n 個の奇数の和を帰納法で示す"

Introduction "
### 和と平方の増え方
`2 * i + 1` は、`i` が0、1、2と増えるにつれて正の奇数1、3、5を順に表します。 `Finset.range n` は0以上 `n` 未満の添字を集めた有限集合です。 `∑ i ∈ Finset.range n, (2 * i + 1)` は、最初の `n` 個の正の奇数を足した値です。たとえば `n = 3` なら、左辺は1 + 3 + 5 = 9です。

この和が `n ^ 2` に等しいことを、数学的帰納法で示しましょう。まず空の和が0であることを使い、`n = 0` で等式を確かめます。これを**基底**といいます。次に `k` 個までの和が `k ^ 2` であると仮定し、次の奇数 `2 * k + 1` を足すと `(k + 1) ^ 2` に等しくなると示します。これを**帰納段階**といいます。

`induction n` を実行すると二つのゴールが出ます。Typewriter では基底から順に処理します。帰納段階の `Nat.succ k` は `k + 1` を表します。
"

/-- 最初の `n` 個の正の奇数の和が `n ^ 2` になることを示してください。 -/
Statement (n : ℕ) : (∑ i ∈ Finset.range n, (2 * i + 1)) = n ^ 2 := by
  Hint "`induction {n}` を実行して、基底と帰納段階に分けましょう。"
  induction n
  · Hint "基底では和の項がなく、両辺とも0です。`simp` で、空の和や0の平方を簡約しましょう。"
    simp
  · Hint "帰納段階の変数と仮定は Lean が自動で名づけています。`rename_i k ih` で、それぞれ `k` と `ih` という名前にしましょう。"
    rename_i k ih
    Hint "`rw [Finset.sum_range_succ, {ih}]` を書きましょう。最後に加わる奇数を分け、前までの和を仮定の `{k} ^ 2` に置き換えます。"
    rw [Finset.sum_range_succ, ih]
    Hint "残った等式は `{k} ^ 2 + (2 * {k} + 1) = ({k} + 1) ^ 2` です。`ring` で多項式を展開し、同じ形だと確かめましょう。"
    ring

NewTactic induction rename_i simp
NewTheorem Finset.sum_range_succ
NewDefinition Finset.range Nat.succ

Conclusion "
### 紙に書くとき
> n = 0 では空の和と0²はともに0である。最初の k 個の正の奇数の和が k² であると仮定する。次の奇数は 2k + 1 なので、k + 1 個の和は k² + 2k + 1 = (k + 1)² である。したがって帰納法により、任意の自然数 n について最初の n 個の奇数の和は n² である。

基底で出発点を示し、帰納段階で正しさを次の数に引き継ぎました。
"
