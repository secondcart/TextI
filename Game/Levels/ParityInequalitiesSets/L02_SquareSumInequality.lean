import Game.Doc.ParityInequalitiesSets


/--
**Leanでの定理名：** `square_sum_ineq`

### 数学的な意味

二つの実数の和の2乗は、それぞれの2乗の和の2倍以下です。

### 使用例

実数 x, y に対しゴールが `(x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2)` のとき、次のように書けます。

```lean
exact square_sum_ineq x y
```

ゴールが閉じます。

変数や仮定の名前は例です。実際のゴールに合わせて読み替えてください。
-/
TheoremDoc square_sum_ineq as "和の2乗と2乗の和の不等式（square_sum_ineq）"

World "ParityInequalitiesSets"
Level 2
Title "和の2乗に不等式を使う"

Introduction "
### 考える段階
`(x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2)` を示すには、右辺から左辺を引いた値が0以上だと分かれば十分です。差を展開すると `x ^ 2 - 2 * x * y + y ^ 2` になり、これは `(x - y) ^ 2` の展開と一致します。

### 書く段階
見つけた等式を `have` で明記し、平方の非負性と結び付けます。考える段階では、ゴールからさかのぼって使えそうな式を探せますが、完成した証明では「平方が0以上」という既知の事実から、示したい不等式が従うことを確認します。

なお、式を2乗して得た等式・不等式から、元の式について同じ結論が従うとは限りません。証明で使う推論の向きにも注意しましょう。

### 新しいタクティク `nlinarith`
`nlinarith` は、2乗や変数どうしの積を含む等式・不等式を扱うタクティクです。今回はまず、`ring` で差の等式を示し、`linarith only` で平方の非負性を使う方法を学びます。`nlinarith` を使った短い別解は、クリア後に確認しましょう。
"

/-- 実数 `x` と `y` について、和の2乗がそれぞれの2乗の和の2倍以下であることを示してください。 -/
Statement square_sum_ineq (x y : ℝ) :
    (x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by
  Hint (strict := true) "補助命題は証明と一緒に入力します。`have hid : 2 * ({x} ^ 2 + {y} ^ 2) - ({x} + {y}) ^ 2 = ({x} - {y}) ^ 2 := by ring` と書きましょう。完了すると名前の付いた事実を元のゴールで利用できます。"
  have hid : 2 * (x ^ 2 + y ^ 2) - (x + y) ^ 2 = (x - y) ^ 2 := by ring
  Hint "`sq_nonneg ({x} - {y})` が平方の非負性を示します。等式 `{hid}` とこの性質から `linarith only [{hid}, sq_nonneg ({x} - {y})]` で結論を得ましょう。"
  linarith only [hid, sq_nonneg (x - y)]

NewTactic nlinarith

Conclusion "
### 紙に書く証明
> 展開して整理すると `2(x² + y²) − (x + y)² = (x − y)²` である。実数の平方は0以上だから、右辺は0以上である。したがって `(x + y)² ≤ 2(x² + y²)` が成り立つ。

方針は右辺と左辺の差を調べることです。`ring` が局所計算、`sq_nonneg` が既知の事実、`linarith` が二つを結び付ける最後の推論に対応します。

### `nlinarith` を使う別解
`nlinarith` は、2乗を含む式の整理も扱えます。この問題なら、`nlinarith [sq_nonneg (x - y)]` でも証明できます。ここで `sq_nonneg (x - y)` は `(x - y) ^ 2 ≥ 0` という手がかりです。`nlinarith` が何も手がかりを与えずに証明方針を発見しているわけではありません。

次の第9問や第12問では、`ring` と `linarith only` による方法、または `nlinarith` による方法を自分で選んでみましょう。
"
