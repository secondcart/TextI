import Game.Doc.EquivalenceSets
import Game.Levels.Even
import Game.Levels.ContrapositionParity

/--
**Leanでの定理名：** `even_iff_even_square`

### 数学的な意味

整数 `n` が偶数であることと、その2乗が偶数であることは同値です。

### 使用例

整数 n と `hn : IsEven n` があるとき、次のように書けます。

```lean
exact (even_iff_even_square n).mp hn
```

ゴール `IsEven (n ^ 2)` を示します。逆方向は `.mpr` です。

変数や仮定の名前は例です。実際のゴールに合わせて読み替えてください。
-/
TheoremDoc even_iff_even_square as "整数とその2乗の偶数性は同値（even_iff_even_square）"

World "EquivalenceSets"
Level 4
Title "整数とその2乗の偶数性は同値"

Introduction "
第1回の `even_square` では、整数が偶数ならその2乗も偶数だと示しました。第5回の `even_of_even_square_custom` では、その2乗が偶数ならもとの整数も偶数だと示しました。

今回のゴールは `IsEven n ↔ IsEven (n ^ 2)` です。`constructor` で同値を二つの向きに分け、以前の定理をそれぞれ使いましょう。
"

/-- 整数 `n` が偶数であることと `n ^ 2` が偶数であることが同値だと示してください。 -/
Statement even_iff_even_square (n : ℤ) :
    IsEven n ↔ IsEven (n ^ 2) := by
  Hint "`constructor` で、整数とその2乗のどちらから出発するかによって、ゴールを二つに分けましょう。"
  constructor
  Hint "最初は `{n}` が偶数なら2乗も偶数という向きです。`intro hn` で `{n}` が偶数という仮定を受け取りましょう。"
  intro hn
  Hint "第1回で証明した `even_square` を `apply` しましょう。すると `{n}` が偶数であることがゴールになります。"
  apply even_square
  Hint "仮定 `{hn}` が、今のゴールそのものです。"
  exact hn
  Hint "次は2乗が偶数ならもとの整数も偶数という向きです。`intro hsq` で仮定を受け取りましょう。"
  intro hsq
  Hint "第5回で証明した `even_of_even_square_custom` を使いましょう。"
  apply even_of_even_square_custom
  Hint "残った2乗の偶数性は、仮定 `{hsq}` で示せます。"
  exact hsq

Conclusion "以前に示した二つの定理を組み合わせ、整数の偶数性とその2乗の偶数性が同値だと示しました。二つの向きで `intro` した仮定を、それぞれ対応する既習の定理に `apply` して使っています。証明の見た目は長くなっても、どの仮定を使ったかが分かる書き方です。"
