import Game.Doc.Quantifiers
import Game.Mathlib.ParityInequalitiesSets
import Game.Topics.Parity

/-- `nlinarith` は、2乗や変数どうしの積を含む等式・不等式を扱うタクティクです。`nlinarith only [h]` と書くと、仮定のうち `h` を指定してゴールを示します。 -/
TacticDoc nlinarith

/--
**Leanでの定理名：** `Int.even_or_odd'`

### 数学的な意味

どの整数 `n` についても、`n = 2 * k` または `n = 2 * k + 1` を満たす整数 `k` が存在します。`Int.even_or_odd' n` から、整数 `k` と二通りの等式を取り出せます。

### 使用例

整数 n の偶奇で場合分けするとき、次のように書けます。

```lean
rcases Int.even_or_odd' n with ⟨k, hk⟩
```

整数 k と二通りの等式の選言 hk を得ます。続けて `rcases hk with heven | hodd` と場合分けできます。

変数や仮定の名前は例です。実際のゴールに合わせて読み替えてください。
-/
TheoremDoc Int.even_or_odd' as "整数は偶数または奇数（Int.even_or_odd'）"

/--
`show 命題` は、定義上その命題と一致するゴールを選び、指定した形で明示します。

### 二つの使い方

1. これから示すべき命題をコード中に明記し、証明を読みやすくする。
2. ゴールを定義上等しい、より扱いやすい命題に書き換える。

一つ目の使い方では、ゴールの内容が変わらなくても意味があります。例えば、`a + b = 2 * (k + l)` がゴールなら、`show a + b = 2 * (k + l)` と書くことで、コードだけを読む人に示すべき等式を伝えられます。

`show` 自体は命題の証明を与える操作ではありません。続けてその命題を証明します。
-/
TacticDoc «show»
