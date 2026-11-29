import Game.Doc.ProofPlanning

set_option tactic.hygienic true

/-- 任意の自然数 `n` について、整数 `7 ^ n - 1` は6の倍数です。 -/
TheoremDoc six_dvd_seven_pow_sub_one as "7の累乗から1を引くと6の倍数"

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
  · Hint (hidden := true) "指数が0なら、7の0乗は1なので、そこから1を引くと0です。0は6の倍数と `simp` で示せます。"
    simp
  · Hint (hidden := true) "次の指数を扱うゴールに進みました。`rename_i n ih` で、元の指数に `n`、その指数についての帰納法の仮定に `ih` と名前を付けます。"
    rename_i n ih
    Hint (hidden := true) "帰納法の仮定には、`7 ^ {n} - 1` が6の倍数だと書かれています。`rcases {ih} with ⟨k, hk⟩` で、6を掛ける整数とその等式を取り出しましょう。"
    rcases ih with ⟨k, hk⟩
    Hint (hidden := true) "次の段階では、`7 ^ ({n} + 1) - 1` を前の段階の式の7倍に6を足した形で表せます。`{hk}` を代入して6をくくり、残る整数を `refine` で選びましょう。"
    refine ⟨7 * k + 1, ?_⟩
    Hint (hidden := true) "残った等式は `calc` で順につなげます。Typewriter では Ctrl+Enter で改行して字下げし、全体を書いてから Enter で実行できます。

```lean
calc
  (7 : ℤ) ^ ({n} + 1) - 1 = 7 * ((7 : ℤ) ^ {n} - 1) + 6 := by
    rw [pow_succ]
    ring
  _ = 7 * (6 * {k}) + 6 := by rw [{hk}]
  _ = 6 * (7 * {k} + 1) := by ring
```"
    calc
      (7 : ℤ) ^ (n + 1) - 1 = 7 * ((7 : ℤ) ^ n - 1) + 6 := by
        rw [pow_succ]
        ring
      _ = 7 * (6 * k) + 6 := by rw [hk]
      _ = 6 * (7 * k + 1) := by ring

Conclusion "
帰納法の仮定を倍数の定義に戻し、7^(n+1)−1=7(7^n−1)+6を利用して次の指数の証人を得ました。指数は0以上の自然数ですが、整除の証人と引き算は整数で扱っています。`calc` の各行で、累乗の性質、帰納法の仮定、式変形のどれを使ったか説明してみましょう。
"
