import Game.Doc.ParityInequalitiesSets

World "ParityInequalitiesSets"
Level 10
Title "3の倍数どうしの差も3の倍数"

Introduction "
`3 ∣ a` は、整数 `a` が3の倍数であるという意味です。ここでは、二つの3の倍数の差が、やはり3の倍数になると示します。

結論を定義で読み直すと、`a - b = 3 * k` となる整数 `k` を探す問題になります。仮定の定義から取り出せる整数を、どう組み合わせればよいか考えましょう。
"

/-- 3の倍数である二つの整数について、その差も3の倍数だと示してください。 -/
Statement (a b : ℤ) (ha : 3 ∣ a) (hb : 3 ∣ b) : 3 ∣ a - b := by
  Hint (hidden := true) "各仮定から、3を掛ける整数とその等式を取り出しましょう。"
  rcases ha with ⟨m, hm⟩
  rcases hb with ⟨n, hn⟩
  Hint (hidden := true) "`{hm}` と `{hn}` を代入して、差の式から3をくくり出すとどうなりますか。"
  use m - n
  rw [hm, hn]
  ring

Conclusion "
### 紙に書く証明
> `a = 3m`、`b = 3n` と書ける整数 `m, n` を取る。`a − b = 3m − 3n = 3(m − n)` であり、`m − n` は整数だから、`a − b` は3の倍数である。
"
