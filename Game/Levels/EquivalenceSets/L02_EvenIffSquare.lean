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
### 以前の定理を組み合わせる
第1回の `even_square` では、整数が偶数ならその2乗も偶数だと示しました。第5回の `even_of_even_square_custom` では、その2乗が偶数なら元の整数も偶数だと示しました。

今回は定義から証明し直すのではなく、前問と同じように `constructor` で同値を二つの含意に分け、以前の定理を再利用します。右側の Theorems で定理名と型を確認しましょう。

### 含意の証明をそのまま使う
`even_square n` は、整数を指定した段階ではまだ偶数であるという仮定を受け取っていません。この式自体が `IsEven n → IsEven (n ^ 2)` の証明です。同様に `even_of_even_square_custom n` は `IsEven (n ^ 2) → IsEven n` の証明です。

ゴールが含意そのもので、すでにその証明があるなら、`intro` で仮定を受け取る必要はありません。`exact` に定理と整数 `n` を渡すだけで、その向きの証明が完成します。
"

/-- 整数 `n` が偶数であることと `n ^ 2` が偶数であることが同値だと示してください。 -/
Statement even_iff_even_square (n : ℤ) :
    IsEven n ↔ IsEven (n ^ 2) := by
  Hint "`constructor` で同値を二つの含意に分けましょう。"
  constructor
  Hint "最初は `{n}` が偶数なら2乗も偶数という向きです。Theorems で第1回の定理 `even_square` を確認しましょう。`exact even_square {n}` で、この含意そのものの証明を渡せます。"
  exact even_square n
  Hint "次は2乗が偶数なら元の整数も偶数という向きです。第5回の定理を利用し、`exact even_of_even_square_custom {n}` と入力しましょう。"
  exact even_of_even_square_custom n

Conclusion "
### 二つの定理を一つにまとめる
第1回の直接証明と第5回の対偶法で得られた定理を組み合わせ、同値命題を証明しました。`even_square n` と `even_of_even_square_custom n` はそれぞれ含意の証明です。`constructor` の後の二つのゴールと型が一致するので、`exact` でそのまま使えます。

### 別解：仮定を受け取ってから定理を使う
従来どおり、二つの向きでそれぞれ仮定を受け取り、`apply` と `exact` を使うこともできます。

```lean
constructor
intro hn
apply even_square
exact hn
intro hsq
apply even_of_even_square_custom
exact hsq
```

### 発展：二方向の証明を直接組にする
二方向の証明を `⟨証明1, 証明2⟩` の形でまとめることもできます。

```lean
exact ⟨even_square n, even_of_even_square_custom n⟩
```

どの方法でも構いません。今回は `constructor` で二方向を確認し、定理の型を読んで使う練習をしました。すでに証明した定理を再利用することで、新しい定理を効率よく組み立てられます。
"
