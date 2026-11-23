import Game.Doc.ParityInequalitiesSets

/-- 二つの実数の和の2乗は、それぞれの2乗の和の2倍以下です。 -/
TheoremDoc square_sum_ineq as "和の2乗と2乗の和の不等式"

World "ParityInequalitiesSets"
Level 2
Title "和の2乗に不等式を使う"

Introduction "
### 考える段階
`(x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2)` を示すには、右辺から左辺を引いた値が0以上だと分かれば十分です。差を展開すると `x ^ 2 - 2 * x * y + y ^ 2` になり、これは `(x - y) ^ 2` の展開と一致します。

### 書く段階
見つけた等式を `have` で明記し、平方の非負性と結び付けます。考える段階では、ゴールからさかのぼって使えそうな式を探せます。完成した証明は、既に分かっている事実からゴールが従う順に書きます。例えば `x ≥ -x` の両辺を平方すると等しい式になりますが、元の不等式は `x = -1` では成り立ちません。
"

/-- 実数 `x` と `y` について、和の2乗がそれぞれの2乗の和の2倍以下であることを示してください。 -/
Statement square_sum_ineq (x y : ℝ) :
    (x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by
  Hint "右辺と左辺の差がどんな平方になるかを `have hid : 2 * ({x} ^ 2 + {y} ^ 2) - ({x} + {y}) ^ 2 = ({x} - {y}) ^ 2 := by ring` で確かめます。`ring` は等式の両辺が同じ式に展開されることを確認します。"
  have hid : 2 * (x ^ 2 + y ^ 2) - (x + y) ^ 2 = (x - y) ^ 2 := by ring
  Hint "`sq_nonneg ({x} - {y})` が平方の非負性を示します。等式 `{hid}` とこの性質から `linarith only [{hid}, sq_nonneg ({x} - {y})]` で結論を得ましょう。"
  linarith only [hid, sq_nonneg (x - y)]

NewTactic nlinarith

Conclusion "
### 紙に書く証明
> 展開して整理すると `2(x² + y²) − (x + y)² = (x − y)²` である。実数の平方は0以上だから、右辺は0以上である。したがって `(x + y)² ≤ 2(x² + y²)` が成り立つ。

方針は右辺と左辺の差を調べることです。`ring` が局所計算、`sq_nonneg` が既知の事実、`linarith` が二つを結び付ける最後の推論に対応します。
"
