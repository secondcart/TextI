import Game.Topics.Multiples

/-- `MultipleOf m n` と `m ∣ n` は、整数 `n` が `m` の倍数であるという同じ条件を表します。 -/
TheoremDoc multiple_of_iff_dvd as "倍数の定義と整除の記号"

World "LogicMultiples"
Level 11
Title "倍数の定義と割り切れることをつなぐ"

Introduction "
`MultipleOf m n` は、整数 `n` が `m` の倍数という意味です。標準の記号 `m ∣ n` も、`n = m * k` を満たす整数 `k` があると定義されています。ここで記号の左右の順序を確かめましょう。

同じ定義に戻る命題の証明は、Lean でもそのまま渡せます。`constructor` で二つの向きに分け、`intro h` で一方を受け取り、`exact h` でその証明をもう一方のゴールに使います。
"

/-- 整数について、`MultipleOf m n` と `m ∣ n` が同値だと示してください。 -/
Statement multiple_of_iff_dvd (m n : ℤ) : MultipleOf m n ↔ m ∣ n := by
  Hint "`constructor` で、二つの書き方が互いにもう一方を導くことを示しましょう。"
  constructor
  · intro h
    Hint "`{h}` はゴールと同じ等式の存在を示しています。`exact {h}` で使えます。"
    exact h
  · intro h
    Hint "逆の向きも定義を開けば同じ形です。`exact {h}` で証明できます。"
    exact h

Conclusion "`m ∣ n` を使うと、倍数を表す式を短く書けます。以降、どちらの書き方でも中身が同じことを利用できます。"
