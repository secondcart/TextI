import Game.Topics.Multiples

World "LogicMultiples"
Level 9
Title "10の倍数は5の倍数である"

Introduction "
### 倍数の定義を読む
整数 `n` が `m` の倍数であるとは、ある整数 `k` が存在して `n = m * k` と書けることです。このゲームでは次のように定義しています。

```lean
def MultipleOf (m n : ℤ) : Prop :=
  ∃ k : ℤ, n = m * k
```

例えば `MultipleOf 10 n` は「`n` は10の整数倍である」という意味です。第1回の「偶数」の定義と同じく、掛ける数が**整数**であることが重要です。

### 数学的な証明方針
`n` は10の倍数なので、ある整数 `k` によって `n = 10 * k` と書けます。10は5の2倍だから、`n = 5 * (2 * k)` です。`2 * k` は整数なので、`n` は5の倍数です。

Leanでは `rcases` で整数 `k` と等式を取り出し、`unfold` でゴールを倍数の定義に戻し、`use` で証人 `2 * k` を指定します。その後 `rw` と `ring` で等式を確かめます。
"

/-- 10の倍数である整数 `n` は、5の倍数でもあることを示してください。 -/
Statement (n : ℤ) (h : MultipleOf 10 n) : MultipleOf 5 n := by
  Hint (hidden := true) "仮定や定理から必要な情報を取り出します。例えば `rcases {h} with ⟨k, hk⟩` と入力しましょう。新しく付ける名前は自由です。"
  rcases h with ⟨k, hk⟩
  unfold MultipleOf
  Hint (hidden := true) "10は5の2倍です。仮定から得た等式の右辺を、5に整数を掛けた形に書き直してみましょう。5に何を掛ければ `n` になるでしょうか。"
  use 2 * k
  rw [hk]
  ring

NewDefinition MultipleOf

Conclusion "
### 紙に書く証明
`n` は10の倍数なので、ある `k ∈ ℤ` が存在して `n = 10k = 5(2k)` と書けます。`2k ∈ ℤ` だから `n` は5の倍数です。

数学では倍数の定義に戻って整数 `2k` を見つけました。Leanでは `rcases` で仮定を展開し、`use 2 * k` でその整数を指定しました。
"
