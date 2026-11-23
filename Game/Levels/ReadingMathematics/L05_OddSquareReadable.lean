import Game.Doc.ProofPlanning

/-- 奇数を2乗すると奇数になります。奇数の定義から整数を一つ選び、等式を順につないで示せます。 -/
TheoremDoc odd_square_readable as "奇数の平方は奇数"

World "ReadingMathematics"
Level 5
Title "読んだ証明を見ずに奇数の平方を示す"

Introduction "
### 奇数の平方の証明を読む
> **命題**　整数 n が奇数なら、n の平方は奇数である。
>
> **証明**　n は奇数なので、ある整数 k があって n = 2k + 1 と書ける。両辺を2乗すると、n² = (2k + 1)² = 4k² + 4k + 1 となる。これは 2(2k² + 2k) + 1 に等しく、2k² + 2k は整数である。したがって n² は奇数である。

まず、①仮定、②結論、③使った定義、④証明の方針、⑤決め手になった計算を探しましょう。次に方針を自分の言葉で言い直し、Lean の証明を組み立てます。等式を順につなぐときは、Typewriter で Ctrl+Enter を押して `calc` をまとめて入力できます。
"

/-- 奇数 `n` の2乗も奇数になることを示してください。 -/
Statement odd_square_readable (n : ℤ) (hn : IsOdd n) :
    IsOdd (n ^ 2) := by
  Hint (hidden := true) "仮定 `{hn}` を奇数の定義に戻すと、`{n}` をある整数の2倍に1を足した形で表せます。結論では、同じ形を `{n} ^ 2` について作ります。"
  rcases hn with ⟨k, hk⟩
  unfold IsOdd
  Hint (hidden := true) "`{hk}` を使って `{n} ^ 2` を書き換え、平方を展開してみましょう。定数の1を除いた部分から2をくくると、どの整数を選べばよいでしょうか。"
  refine ⟨2 * k ^ 2 + 2 * k, ?_⟩
  calc
    n ^ 2 = (2 * k + 1) ^ 2 := by rw [hk]
    _ = 2 * (2 * k ^ 2 + 2 * k) + 1 := by ring

Conclusion "奇数の平方を示すという目的から、必要な整数を選ぶ方針を立て、等式を順につないで証明を再現しました。"
