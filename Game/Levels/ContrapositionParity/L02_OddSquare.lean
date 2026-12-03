import Game.Doc.ContrapositionParity

/--
**Leanでの定理名：** `odd_square_custom`

### 数学的な意味

奇数を2乗すると、結果も奇数です。

### 使用例

整数 n に対しゴールが `IsOdd (n ^ 2)` のとき、次のように書けます。

```lean
apply odd_square_custom
```

`IsOdd n` を示します。

変数や仮定の名前は例です。実際のゴールに合わせて読み替えてください。
-/
TheoremDoc odd_square_custom as "奇数の2乗は奇数（odd_square_custom）"

World "ContrapositionParity"
Level 2
Title "奇数の2乗は奇数"

Introduction "
`hn : IsOdd n` は、`n` が奇数であるという仮定です。第4回で使った奇数の定義から、ある整数 `k` を使って `n = 2 * k + 1` と書けます。

ゴールも奇数の証明なので、`n ^ 2` を「ある整数を2倍して1を足した数」として書きます。`(2 * k + 1) ^ 2` を展開すると、どの部分から2をくくり出せるでしょうか。
"

/-- 奇数 `n` の2乗も奇数であることを示してください。 -/
Statement odd_square_custom (n : ℤ)
    (hn : IsOdd n) : IsOdd (n ^ 2) := by
  Hint "`rcases {hn} with ⟨k, hk⟩` で、整数 `k` と等式 `hk` を取り出しましょう。"
  rcases hn with ⟨k, hk⟩
  Hint "`unfold IsOdd` で、`n ^ 2` を奇数の形で書くための整数を選ぶゴールにしましょう。"
  unfold IsOdd
  Hint "`{hk}` によると、`n ^ 2` は `(2 * {k} + 1) ^ 2` です。展開すると `4 * {k} ^ 2 + 4 * {k} + 1` になります。最初の二つの項から2をくくると、`use 2 * {k} ^ 2 + 2 * {k}` で整数を指定できます。"
  use 2 * k ^ 2 + 2 * k
  Hint "`rw [{hk}]` で、ゴールにある `n` を等式の右辺に置き換えましょう。"
  rw [hk]
  Hint "残りは足し算と掛け算、累乗を含む等式です。`ring` で両辺を整理しましょう。"
  ring

Conclusion "
`n = 2k + 1` とおくと、

`n² = (2k + 1)² = 4k² + 4k + 1 = 2(2k² + 2k) + 1`

となります。`2k² + 2k` は整数なので、`n²` は奇数です。Lean の `use 2 * k ^ 2 + 2 * k` は、まさにこの整数を選んでいます。次の問題から、この定理を使えます。
"
