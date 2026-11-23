import Game.Topics.Multiples

World "LogicMultiples"
Level 9
Title "10の倍数は5の倍数である"

Introduction "
### 倍数の定義を読む
`MultipleOf m n` は、「整数 `n` は `m` の倍数である」という意味です。例えば `MultipleOf 10 n` は、10にある整数を掛けて `n` を作れることを表します。
```lean
def MultipleOf (m n : ℤ) : Prop :=
  ∃ k : ℤ, n = m * k
```
`∃ k : ℤ` は「ある整数 `k` が存在する」と読みます。第1回では、2を掛けて元の数になる整数を探しました。ここでは、掛ける数が `m` に変わっています。

### 第1回の考え方を使う
仮定 `h : MultipleOf 10 n` を使って、`n` を5に整数を掛けた形に書けることを示しましょう。第1回では、偶数の仮定から整数と等式を取り出し、別の式が偶数であることを示しました。今回のゴールに必要な整数は、与えられた仮定からどう見つけられるでしょうか。

### タクティクを振り返る
- `rcases` は、存在を示す仮定から整数と等式を取り出します。
- `unfold` は、ゴールにある名前を定義の内容に置き換えます。
- `use` は、存在を示したい整数を指定します。
- `rw` は、わかっている等式を使って式を書き換えます。
- `ring` は、両辺の式を整理して等しさを確かめます。
"

/-- 10の倍数である整数 `n` は、5の倍数でもあることを示してください。 -/
Statement (n : ℤ) (h : MultipleOf 10 n) : MultipleOf 5 n := by
  rcases h with ⟨k, hk⟩
  unfold MultipleOf
  Hint (hidden := true) "10は5の2倍です。仮定から得た等式の右辺を、5に整数を掛けた形に書き直してみましょう。5に何を掛ければ `n` になるでしょうか。"
  use 2 * k
  rw [hk]
  ring

NewDefinition MultipleOf

Conclusion "10の倍数という仮定から、5に掛ける整数を見つけることができました。"
