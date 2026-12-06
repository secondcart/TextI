import Game.Doc.ProofPlanning

set_option tactic.hygienic true

/--
**Leanでの定理名：** `six_dvd_seven_pow_sub_one`

### 数学的な意味

任意の自然数 `n` について、整数 `7 ^ n - 1` は6の倍数です。

### 使用例

自然数 n に対しゴールが `(6 : ℤ) ∣ (7 : ℤ) ^ n - 1` のとき、次のように書けます。

```lean
exact six_dvd_seven_pow_sub_one n
```

ゴールが閉じます。

変数や仮定の名前は例です。実際のゴールに合わせて読み替えてください。
-/
TheoremDoc six_dvd_seven_pow_sub_one as "7の累乗から1を引くと6の倍数（six_dvd_seven_pow_sub_one）"

/--
**Leanでの定理名：** `Eq.trans`

### 数学的な意味

`Eq.trans` は `a = b` と `b = c` をつないで `a = c` を示します。二つの等式の証明を順に渡すと、共通する中間の式を Lean が推論します。

### 使用例

`hab : a = b` と `hbc : b = c` があるとき、次のように書けます。

```lean
exact Eq.trans hab hbc
```

ゴール `a = c` を示します。

変数や仮定の名前は例です。実際のゴールに合わせて読み替えてください。
-/
TheoremDoc Eq.trans as "二つの等式をつなぐ（Eq.trans）"

World "ComprehensiveReview"
Level 5
Title "7の累乗から1を引いた数は6の倍数"

Introduction "
### 指数が一つ増えるときの関係を探す
この問題では、自然数 `n` が変わるたびに整数 `7 ^ n - 1` が変わります。`(6 : ℤ) ∣ (7 : ℤ) ^ n - 1` は、この整数が6の倍数だという主張です。Lean の自然数には0が含まれます。この命題では指数が0の場合も含めて証明します。

まず小さい指数の値を確かめ、ある指数で分かったことを次の指数で使えるか考えましょう。`7 ^ (n + 1)` と `7 ^ n` の関係を見ると、これまで学んだどの証明方法が使えそうでしょうか。
"

/-- 任意の自然数 `n` について、整数 `7 ^ n - 1` が6の倍数になることを示してください。 -/
Statement six_dvd_seven_pow_sub_one (n : ℕ) : (6 : ℤ) ∣ (7 : ℤ) ^ n - 1 := by
  Hint (hidden := true) "指数を一つ増やすときに前の結果を使えるか考えましょう。数学的帰納法で0の場合と次の指数の場合を扱います。"
  induction n
  Hint (hidden := true) "指数が0なら、7の0乗は1なので、そこから1を引くと0です。0は6の倍数と `simp` で示せます。"
  simp
  Hint (hidden := true) "帰納段階の変数や仮定に `✝` が付くなど、そのまま参照できない場合は `rename_i n ih` で名前を付けましょう。既に名前を付けた場合は不要です。以下の名前は実際に付けた名前に合わせてください。帰納法の仮定には、`7 ^ n - 1` が6の倍数だと書かれています。`rcases ih with ⟨k, hk⟩` で、6を掛ける整数とその等式を取り出しましょう。"
  rename_i n ih
  rcases ih with ⟨k, hk⟩
  Hint (hidden := true) "次の段階では、`7 ^ ({n} + 1) - 1` を前の段階の式の7倍に6を足した形で表せます。`{hk}` を代入して6をくくり、残る整数を `use` で指定しましょう。"
  use 7 * k + 1
  Hint (hidden := true) (strict := true) "中間の式を `7 * ((7 : ℤ) ^ {n} - 1) + 6` とします。累乗を展開して最初の等式を示しましょう。`have hleft : (7 : ℤ) ^ ({n} + 1) - 1 = 7 * ((7 : ℤ) ^ {n} - 1) + 6 := by rw [pow_succ]; ring` と書けます。"
  have hleft : (7 : ℤ) ^ (n + 1) - 1 = 7 * ((7 : ℤ) ^ n - 1) + 6 := by rw [pow_succ]; ring
  Hint (hidden := true) (strict := true) "中間の式に帰納法の仮定から得た等式 `{hk}` を代入し、6をくくります。`have hright : 7 * ((7 : ℤ) ^ {n} - 1) + 6 = 6 * (7 * {k} + 1) := by rw [{hk}]; ring` と書きましょう。"
  have hright : 7 * ((7 : ℤ) ^ n - 1) + 6 = 6 * (7 * k + 1) := by rw [hk]; ring
  Hint (hidden := true) "二つの等式がそろいました。`exact Eq.trans {hleft} {hright}` でつなぎましょう。"
  exact Eq.trans hleft hright

NewTheorem Eq.trans

Conclusion "
帰納法の仮定を倍数の定義に戻し、7^(n+1)−1=7(7^n−1)+6を利用して次の指数の証人を得ました。二つの等式を `hleft` と `hright` として別々に証明し、`Eq.trans` でつなぎました。指数は0以上の自然数ですが、整除の証人と引き算は整数で扱っています。各タクティクで、累乗の性質、帰納法の仮定、式変形のどれを使ったか説明してみましょう。

### 発展的な別解：中間の式を直接指定する
`use 7 * k + 1` の後の最後の3行は、次の5行でも書けます。

```lean
refine Eq.trans (b := 7 * ((7 : ℤ) ^ n - 1) + 6) ?_ ?_
rw [pow_succ]
ring
rw [hk]
ring
```

`refine` は `⟨...⟩` の形に限らず、定理を部分的に適用する場合にも使えます。`(b := t)` は名前付き引数で、定理の中間の値 `b` に `t` を指定する記法です。二つの `?_` は、それぞれこれから証明する命題を残します。模範解答のように補助命題を別々に証明する方法でも構いません。
"
