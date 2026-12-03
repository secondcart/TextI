import Game.Doc.Induction

set_option tactic.hygienic true

/--
**Leanでの定理名：** `pow_two_ge_succ`

### 数学的な意味

どの自然数 `n` についても、`2 ^ n` は `n + 1` 以上です。

### 使用例

自然数 n に対しゴールが `n + 1 ≤ 2 ^ n` のとき、次のように書けます。

```lean
exact pow_two_ge_succ n
```

ゴールが閉じます。

変数や仮定の名前は例です。実際のゴールに合わせて読み替えてください。
-/
TheoremDoc pow_two_ge_succ as "2の累乗は自然数に1を足した数以上（pow_two_ge_succ）"

World "Induction"
Level 6
Title "2の累乗と一次式を比べる"

Introduction "
### 不等式を帰納法で示す
示す命題は `n + 1 ≤ 2 ^ n` です。基底では `n = 0` を代入して確かめます。帰納段階では `k + 1 ≤ 2 ^ k` を仮定し、次の `k + 1` に対する不等式を示します。

`pow_succ` は、指数を一つ増やすと底をもう一回掛けることを表す定理です。`2 ^ (k + 1)` を `2 ^ k * 2` と書くと、帰納法の仮定 `k + 1 ≤ 2 ^ k` を使えます。この仮定の両辺を2倍すると `2 * (k + 1) ≤ 2 ^ k * 2` で、`k + 2 ≤ 2 * (k + 1)` も成り立ちます。
"

/-- 自然数 `n` に対して、`n + 1 ≤ 2 ^ n` を帰納法で示してください。 -/
Statement pow_two_ge_succ (n : ℕ) : n + 1 ≤ 2 ^ n := by
  Hint "`induction {n}` で、基底と帰納段階のゴールに分けましょう。"
  induction n
  Hint "基底では `0 + 1 ≤ 2 ^ 0` を確かめます。`norm_num` で両辺を計算しましょう。"
  norm_num
  Hint "帰納段階に進みました。`rename_i k ih` で自然数と帰納法の仮定に名前をつけ、`rw [pow_succ]` で右辺の累乗を一段展開しましょう。"
  rename_i k ih
  rw [pow_succ]
  Hint "帰納法の仮定 `ih` は `k + 1 ≤ 2 ^ k` です。右辺を2倍でき、さらに `k + 2 ≤ 2 * (k + 1)` なので、`omega` で残った不等式を示せます。"
  omega

NewTheorem pow_succ

Conclusion "指数を一つ増やしたときの式を展開し、帰納法の仮定から次の不等式を示しました。"
