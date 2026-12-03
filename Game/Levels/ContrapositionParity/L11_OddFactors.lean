import Game.Doc.ContrapositionParity
import Game.Levels.ContrapositionParity.L03_NotEvenIsOdd
import Game.Levels.ContrapositionParity.L04_OddNotEven
import Game.Levels.Even


/--
**Leanでの定理名：** `odd_of_odd_mul_custom`

### 数学的な意味

二つの整数の積が奇数なら、両方の因子も奇数です。

### 使用例

整数 a, b と `h : IsOdd (a * b)` があるとき、次のように書けます。

```lean
rcases odd_of_odd_mul_custom a b h with ⟨ha, hb⟩
```

`ha : IsOdd a` と `hb : IsOdd b` を得ます。

変数や仮定の名前は例です。実際のゴールに合わせて読み替えてください。
-/
TheoremDoc odd_of_odd_mul_custom as "奇数の積の因子はどちらも奇数（odd_of_odd_mul_custom）"

World "ContrapositionParity"
Level 11
Title "積が奇数なら掛けた二つの整数も奇数"

Introduction "
### 二つの整数を一つずつ調べる
積 `a * b` が奇数だと仮定します。示すことは、`a` が奇数であることと `b` が奇数であることの両方です。結論の `∧` は、この二つを同時に求めています。

まず、第4問で示した `odd_not_even_custom` を使うと、積 `a * b` が**偶数ではない**ことが分かります。この事実は `a` と `b` の両方を調べるときに使えるので、`have ... := by ...` で先に証明しておきましょう。

次に `constructor` で二つのゴールに分けます。第3問の `not_even_is_odd` を使えば、それぞれが奇数であることを示すために、**偶数だと仮定すると矛盾する**ことを示せば十分です。

### 掛け算の順序に注意する
第1回の `even_mul` は、「左側の因子が偶数なら、その積も偶数」という定理です。`a` が偶数ならそのまま使えますが、`b` が偶数なら、掛け算の交換法則 `mul_comm` を使って `a * b` を `b * a` に書き換えます。
"

/-- 二つの整数 `a` と `b` の積が奇数ならば、`a` と `b` はどちらも奇数だと示してください。 -/
Statement odd_of_odd_mul_custom (a b : ℤ) :
    IsOdd (a * b) → (IsOdd a ∧ IsOdd b) := by
  intro hab
  Hint (hidden := true) (strict := true) "補助命題は証明と一緒に入力します。`have hnot : ¬ IsEven ({a} * {b}) := by apply odd_not_even_custom; exact {hab}` と書きましょう。完了すると名前の付いた事実を元のゴールで利用できます。"
  have hnot : ¬ IsEven (a * b) := by apply odd_not_even_custom; exact hab
  Hint (hidden := true) "ゴールは `IsOdd a ∧ IsOdd b` です。`constructor` で、`a` と `b` の奇数性を別々に示しましょう。"
  constructor
  Hint (hidden := true) "まず `IsOdd a` を示します。第3問の `not_even_is_odd` を `apply` すると、『`a` は偶数ではない』というゴールに変わります。"
  apply not_even_is_odd
  Hint (hidden := true) "`intro ha` で `a` が偶数だと仮定しましょう。積が偶数でないという `{hnot}` と矛盾させます。"
  intro ha
  Hint (hidden := true) "`apply {hnot}` で、ゴールを `IsEven (a * b)` に変えます。"
  apply hnot
  Hint (hidden := true) "`apply even_mul` で、『`a` は偶数』を示すゴールに変えましょう。"
  apply even_mul
  exact ha
  Hint (hidden := true) "次に `IsOdd b` を示します。第3問の定理を使って、`b` が偶数ではないことを示しましょう。"
  apply not_even_is_odd
  intro hb
  Hint (hidden := true) "`b` が偶数だと仮定しました。`apply {hnot}` で `IsEven (a * b)` を示すゴールに変えましょう。"
  apply hnot
  Hint (hidden := true) "`even_mul` は左側の因子が偶数であるときに使えます。`rw [mul_comm]` でゴールの `a * b` を `b * a` に書き換えましょう。`mul_comm` は掛け算の順序を入れ替える定理です。"
  rw [mul_comm]
  Hint (hidden := true) "ゴールが `IsEven (b * a)` になりました。`apply even_mul` で `IsEven b` に帰着させ、仮定 `{hb}` を `exact` で使いましょう。"
  apply even_mul
  exact hb

NewTheorem mul_comm

Conclusion "
### 数学的な証明
`a * b` が奇数であるとします。奇数は偶数ではないので、`a * b` は偶数ではありません。

- `a` が偶数なら、第1回の定理により `a * b` も偶数となり、矛盾します。したがって `a` は偶数ではなく、奇数です。
- `b` が偶数なら、交換法則より `a * b = b * a` であり、`b * a` は偶数となって、やはり矛盾します。したがって `b` も奇数です。

よって、`a` と `b` はどちらも奇数です。

### Lean の各操作の意味
- `have hnot : ¬ IsEven (a * b) := by apply odd_not_even_custom; exact hab`：積が偶数ではないことを先に証明して、両方のゴールから利用できるようにします。
- `constructor`：`IsOdd a` と `IsOdd b` の二つのゴールに分けます。
- `apply not_even_is_odd`：奇数性の証明を、偶数ではないことの証明に切り替えます。
- `intro ha`・`intro hb`：それぞれの因子が偶数だと仮定します。
- `apply hnot`：矛盾を示すために、積が偶数であることを証明するゴールに変えます。
- `rw [mul_comm]`：後半で `a * b` を `b * a` に書き換えます。
- `apply even_mul` と `exact`：偶数の因子についての仮定から、積が偶数であることを示します。

第10問と同じく、**補助命題を作り、既習の定理を一つずつ使って証明を進める**ことがポイントです。
"
