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
  Hint (hidden := true) (strict := true) "指数を一つ増やすときに前の結果を使えるか考えましょう。数学的帰納法で0の場合と次の指数の場合を扱います。"
  induction n
  Hint (hidden := true) (strict := true) "指数が0なら、7の0乗は1なので、そこから1を引くと0です。0は6の倍数と `simp` で示せます。"
  simp
  Hint (hidden := true) (strict := true) "帰納段階の変数や仮定に `✝` が付くなど、そのまま参照できない場合は `rename_i n ih` で名前を付けましょう。既に名前を付けた場合は不要です。以下の名前は実際に付けた名前に合わせてください。帰納法の仮定には、`7 ^ n - 1` が6の倍数だと書かれています。`rcases ih with ⟨k, hk⟩` で、6を掛ける整数とその等式を取り出しましょう。"
  rename_i n ih
  rcases ih with ⟨k, hk⟩
  Hint (hidden := true) (strict := true) "次の段階では、`7 ^ ({n} + 1) - 1` を前の段階の式の7倍に6を足した形で表せます。`{hk}` を代入して6をくくり、残る整数を `use` で指定しましょう。"
  use 7 * k + 1
  Hint (hidden := true) (strict := true) "累乗の次の段階を前の段階の式で表すには、何を足し引きしますか。"
  Hint (hidden := true) (strict := true) "中間の式を `7 * ((7 : ℤ) ^ {n} - 1) + 6` とします。累乗を展開して最初の等式を示しましょう。`have hleft : (7 : ℤ) ^ ({n} + 1) - 1 = 7 * ((7 : ℤ) ^ {n} - 1) + 6 := by rw [pow_succ]; ring` と書けます。"
  have hleft : (7 : ℤ) ^ (n + 1) - 1 = 7 * ((7 : ℤ) ^ n - 1) + 6 := by rw [pow_succ]; ring
  Hint (hidden := true) (strict := true) "帰納法の仮定から得た倍数の等式を中間式に代入しましょう。"
  Hint (hidden := true) (strict := true) "中間の式に帰納法の仮定から得た等式 `{hk}` を代入し、6をくくります。`have hright : 7 * ((7 : ℤ) ^ {n} - 1) + 6 = 6 * (7 * {k} + 1) := by rw [{hk}]; ring` と書きましょう。"
  have hright : 7 * ((7 : ℤ) ^ n - 1) + 6 = 6 * (7 * k + 1) := by rw [hk]; ring
  Hint (hidden := true) (strict := true) "二つの等式がそろいました。`rw [{hleft}, {hright}]` で順に書き換えましょう。"
  rw [hleft, hright]


Conclusion "帰納法の仮定を倍数の定義に戻し、7^(n+1)−1=7(7^n−1)+6 を利用して次の指数の証人を得ました。二つの等式を用意して順に書き換えました。既習の帰納法と整数の整除を組み合わせています。"
