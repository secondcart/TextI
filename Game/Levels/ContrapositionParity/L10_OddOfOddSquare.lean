import Game.Doc.ContrapositionParity
import Game.Levels.ContrapositionParity.L03_NotEvenIsOdd
import Game.Levels.ContrapositionParity.L04_OddNotEven
import Game.Levels.Even


/--
**Leanでの定理名：** `odd_of_odd_square_custom`

### 数学的な意味

整数の2乗が奇数なら、元の整数も奇数です。

### 使用例

整数 n に対しゴールが `IsOdd n` のとき、次のように書けます。

```lean
apply odd_of_odd_square_custom
```

`IsOdd (n ^ 2)` を示します。

変数や仮定の名前は例です。実際のゴールに合わせて読み替えてください。
-/
TheoremDoc odd_of_odd_square_custom as "2乗が奇数なら元の整数も奇数（odd_of_odd_square_custom）"

World "ContrapositionParity"
Level 10
Title "2乗が奇数なら元の整数も奇数"

Introduction "
### これまでに証明した定理を組み合わせる
`IsOdd (n ^ 2) → IsOdd n` を証明します。第3問の `not_even_is_odd` を使うと、`n` が奇数であることを示す代わりに、`n` が偶数ではないことを示せます。

もし `n` が偶数だったら、第1回の `even_mul` によって `n * n` も偶数です。しかし、最初の仮定では `n ^ 2` は奇数です。この二つを比べれば矛盾が見つかりそうです。

### `pow_two` は何をする定理？
`pow_two` は **2乗を同じ数どうしの掛け算で表す** 等式です。

- `n ^ 2` は `n` の2乗を表します。
- `n * n` は `n` を自分自身に掛けたものです。
- `pow_two` は `n ^ 2 = n * n` という等式を使えるようにします。

例えば、ゴールが `IsEven (n ^ 2)` のときに `rw [pow_two]` と書くと、ゴールは `IsEven (n * n)` に変わります。こうすれば、積が偶数になることを示す `even_mul` を使いやすくなります。

"

/-- 整数 `n` の2乗が奇数ならば、`n` が奇数であることを示してください。 -/
Statement odd_of_odd_square_custom (n : ℤ) :
    IsOdd (n ^ 2) → IsOdd n := by
  intro hodd_sq
  Hint (hidden := true) "まず第3問の `not_even_is_odd` を使いましょう。ゴールが `IsOdd n` なので、`apply not_even_is_odd` とだけ書けば、Lean は対象の整数 `n` を推測できます。"
  apply not_even_is_odd
  Hint (hidden := true) "ゴールは `¬ IsEven n` です。`intro heven` と書いて、`n` が偶数だと仮定しましょう。矛盾を示すゴールになります。"
  intro heven
  Hint (hidden := true) (strict := true) "最初の仮定 `{hodd_sq}` は、`{n} ^ 2` が奇数であるというものです。補助命題は証明と一緒に入力します。`have hnot : ¬ IsEven ({n} ^ 2) := by apply odd_not_even_custom; exact {hodd_sq}` と書きましょう。完了すると名前の付いた事実を元のゴールで利用できます。"
  have hnot : ¬ IsEven (n ^ 2) := by apply odd_not_even_custom; exact hodd_sq
  Hint (hidden := true) "`{hnot} : ¬ IsEven (n ^ 2)` があります。現在のゴール `False` を示すため、`apply {hnot}` で『`n ^ 2` は偶数』というゴールに変えましょう。"
  apply hnot
  Hint (hidden := true) "ゴールは `IsEven (n ^ 2)` です。`pow_two` は `n ^ 2 = n * n` という定理なので、`rw [pow_two]` でゴールを `IsEven (n * n)` に書き換えられます。"
  rw [pow_two]
  Hint (hidden := true) "ゴールが `IsEven (n * n)` になりました。第1回の `even_mul` を `apply even_mul` で使うと、『`n` は偶数』を示せばよくなります。"
  apply even_mul
  Hint (hidden := true) "最後のゴールは `IsEven n` です。これは先ほどの仮定 `{heven}` を `exact {heven}` で使えば完了します。"
  exact heven

NewTheorem pow_two

Conclusion "
### 数学的な証明
`n ^ 2` が奇数だと仮定します。もし `n` が偶数なら、偶数と整数の積は偶数なので、`n * n` は偶数です。ところが `n ^ 2 = n * n` ですから、`n ^ 2` も偶数となり、最初の仮定に矛盾します。よって `n` は偶数ではなく、奇数です。

### Lean の各操作の意味
- `apply not_even_is_odd`：奇数であることを示すために、偶数ではないことを示すゴールへ切り替えます。対象の `n` はゴールから推測されるので、明示的に書く必要はありません。
- `have hnot : ¬ IsEven (n ^ 2) := by apply odd_not_even_custom; exact hodd_sq`：2乗が奇数であるという仮定から、2乗は偶数ではないという補助命題を証明します。
- `apply hnot`：矛盾を示すため、『2乗は偶数である』ことを示すゴールに変えます。
- **`rw [pow_two]`**：`n ^ 2` を `n * n` に書き換えます。これは等しい式どうしの置き換えであり、2乗についての新しい仮定を追加する操作ではありません。
- `apply even_mul`、`exact heven`：`n` が偶数だという仮定から `n * n` も偶数だと証明します。

ここで重要なのは、**前の問題で証明した定理をつなぐ際に、どの定理がどのゴールに対応するかを考えること**です。
"
