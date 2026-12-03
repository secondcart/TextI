import Game.Doc.ContrapositionParity


/--
**Leanでの定理名：** `square_lt_four`

### 数学的な意味

実数の2乗が4未満なら、その実数は `-2` と `2` の間にあります。

### 使用例

実数 x と `h : x ^ 2 < 4` があるとき、次のように書けます。

```lean
rcases square_lt_four x h with ⟨hl, hr⟩
```

`hl : -2 < x` と `hr : x < 2` を得ます。

変数や仮定の名前は例です。実際のゴールに合わせて読み替えてください。
-/
TheoremDoc square_lt_four as "2乗が4未満なら−2と2の間（square_lt_four）"

World "ContrapositionParity"
Level 6
Title "2乗が4未満の実数の範囲"

Introduction "
### 結論を全体として否定する
`-2 < x ∧ x < 2` は、`x` が `-2` と `2` の間にあるという意味です。対偶を取ると、まずこの「かつ」全体の否定が仮定になります。次に、その仮定をド・モルガンの法則で「または」に変えます。すると、`x ≤ -2` と `2 ≤ x` の二つの場合を考えればよいと分かります。

### 仮定を書き換える `at`
第3回7問目の別解で紹介したように、タクティクの後ろに `at h` を付けると、対応するタクティクでは名前が `h` の仮定を操作の対象にできます。今回は `push +distrib Not at hx` によって、仮定 `hx` にある否定を内側へ移し、「かつ」の否定を「または」の形にします。`at` を付けない `push Not` はゴールに働きます。仮定に別の名前を付けた場合は、その名前を `at` の後ろに書きます。

範囲の外側で `4 ≤ x ^ 2` を示すために、境界の `-2` や `2` との差を平方にして使います。各タクティクを1行ずつ入力し、ゴールの変化を確認しましょう。
"

/-- `x ^ 2 < 4` なら、`x` が `-2` と `2` の間にあることを示してください。 -/
Statement square_lt_four (x : ℝ) :
    x ^ 2 < 4 → (-2 < x ∧ x < 2) := by
  Hint "`contrapose` で対偶を取りましょう。ここでは元の結論全体に否定が付きます。"
  contrapose
  Hint "`intro hx` で、`x` が範囲内にあるという「かつ」の否定を仮定として受け取ります。"
  intro hx
  Hint "`push +distrib Not at {hx}` で範囲を外れる場合を `{x} ≤ -2 ∨ 2 ≤ {x}` と書けます。`at {hx}` は操作する仮定を指定します。`push Not` は否定を内側に移し、`+distrib` は「かつ」の否定を「または」の形にします。"
  push +distrib Not at hx
  Hint "`push Not` でゴールも `4 ≤ {x} ^ 2` に書き換えます。`at` を付けないとゴールに働きます。"
  push Not
  Hint "`rcases {hx} with hlo | hhi` で、数直線の左側と右側の場合に分けましょう。"
  rcases hx with hlo | hhi
  Hint (strict := true) "`{x} ≤ -2` の場合です。`({x} + 2) ^ 2 ≥ 0` から `{x} ^ 2` の下限を作り、`{hlo}` と組み合わせる方針を考えましょう。"
  Hint (hidden := true) (strict := true) "平方を展開すると `{x} ^ 2 + 4 * {x} + 4 ≥ 0` です。補助命題は証明と一緒に入力します。`have h : {x} ^ 2 ≥ -4 * {x} - 4 := by linarith only [sq_nonneg ({x} + 2)]` と書きましょう。完了すると名前の付いた事実を元のゴールで利用できます。"
  have h : x ^ 2 ≥ -4 * x - 4 := by linarith only [sq_nonneg (x + 2)]
  Hint "`{hlo}` があるので、`-4 * {x} - 4` は4以上です。`linarith only [{h}, {hlo}]` でこの下限と `{h}` を組み合わせましょう。"
  linarith only [h, hlo]
  Hint "`2 ≤ {x}` の場合は、`({x} - 2) ^ 2` が0以上なので `{x} ^ 2 ≥ 4 * {x} - 4` です。`{hhi}` と組み合わせるために `linarith only [{hhi}, sq_nonneg ({x} - 2)]` と書きましょう。"
  linarith only [hhi, sq_nonneg (x - 2)]

Conclusion "
### 紙に書く証明
> 対偶を示す。分かれるのは `x ≤ −2` と `2 ≤ x` の二つの場合である。前者では `0 ≤ (x + 2)²` より `x² ≥ −4x − 4 ≥ 4` である。後者では `0 ≤ (x − 2)²` より `x² ≥ 4x − 4 ≥ 4` である。どちらの場合も `x² ≥ 4` が成り立つ。

目的は対偶の結論 `4 ≤ x²` を示すことです。方針は数直線の左右で場合分けすること、局所計算は平方が0以上であるという事実から下限を得ることです。
"
