import Game.Doc.Induction

set_option tactic.hygienic true

/--
**Leanでの定理名：** `le_trans`

### 数学的な意味

`le_trans` は `a ≤ b` と `b ≤ c` から `a ≤ c` を示します。二つの不等式の証明を順に渡すと、共通する中間の値を Lean が推論します。

### 使用例

`hab : a ≤ b` と `hbc : b ≤ c` があるとき、次のように書けます。

```lean
exact le_trans hab hbc
```

ゴール `a ≤ c` を示します。

変数や仮定の名前は例です。実際のゴールに合わせて読み替えてください。
-/
TheoremDoc le_trans as "不等式を中間の値でつなぐ（le_trans）"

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
  Hint (hidden := true) "下限 `{hn}` を使って4から帰納法を始められます。Theorems の `Nat.le_induction` の説明を読んでみましょう。"
  induction n, hn using Nat.le_induction
  Hint (hidden := true) "基底では左右とも具体的な自然数です。4の2乗と2の4乗を計算してみましょう。"
  norm_num
  Hint (hidden := true) "帰納段階の自然数、下限、帰納法の仮定に名前をつけると使いやすくなります。右辺の指数が一つ増えた式を2倍の形に書くと、帰納法の仮定と結びつきます。"
  rename_i k hk ih
  rw [pow_succ (2 : ℕ) k]
  Hint (hidden := true) (strict := true) "`{hk} : 4 ≤ {k}` の両辺に `{k}` を掛けると `{k} * 4 ≤ {k} * {k}` です。`Nat.mul_le_mul_left {k} {hk}` がこの不等式の証明です。`have hmul : {k} * 4 ≤ {k} * {k} := by exact Nat.mul_le_mul_left {k} {hk}` で名前を付けましょう。"
  have hmul : k * 4 ≤ k * k := by exact Nat.mul_le_mul_left k hk
  Hint (hidden := true) (strict := true) "中間の値を `2 * {k} ^ 2` に選びます。まず `{hmul}` と `{hk}` から左側の不等式を示しましょう。`have hleft : ({k} + 1) ^ 2 ≤ 2 * {k} ^ 2 := by nlinarith [{hmul}, {hk}]` と書けます。"
  have hleft : (k + 1) ^ 2 ≤ 2 * k ^ 2 := by nlinarith [hmul, hk]
  Hint (hidden := true) (strict := true) "次に帰納法の仮定 `{ih}` の両辺を2倍した不等式を示します。`have hright : 2 * {k} ^ 2 ≤ 2 ^ {k} * 2 := by omega` と書きましょう。"
  have hright : 2 * k ^ 2 ≤ 2 ^ k * 2 := by omega
  Hint (hidden := true) "二つの不等式がそろいました。`exact le_trans {hleft} {hright}` でつなぎましょう。"
  exact le_trans hleft hright

NewTheorem Nat.le_induction Nat.mul_le_mul_left le_trans

Conclusion "4を基底として、`k ≥ 4` と帰納法の仮定を使いました。特に `hmul : 4k ≤ k²` を先に証明してから `(k + 1)² ≤ 2k²` につなげています。`rw [pow_succ (2 : ℕ) k]` と明示したのは、左辺の平方ではなく右辺の `2 ^ (k + 1)` を展開するためです。

中間の値 `2*k^2` を選び、第一の不等式 `hleft` を `nlinarith`、第二の不等式 `hright` を `omega` で示してから、`le_trans hleft hright` でつなぎました。帰納法の仮定 `ih : k^2 ≤ 2^k` は第二の不等式で使っています。どちらも必要な理由を説明してみましょう。

### 発展的な別解：中間の値を直接指定する
`hmul` を証明した後の最後の3行は、次の3行でも書けます。

```lean
refine le_trans (b := 2 * k ^ 2) ?_ ?_
nlinarith [hmul, hk]
omega
```

`refine` は `⟨...⟩` の形に限らず、定理を部分的に適用する場合にも使えます。`(b := t)` は名前付き引数で、定理の中間の値 `b` に `t` を指定する記法です。二つの `?_` は、それぞれこれから証明する命題を残します。模範解答のように補助命題を別々に証明する方法でも構いません。
"
