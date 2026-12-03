import Game.Doc.ParityInequalitiesSets

/--
**Leanでの定理名：** `even_add`

### 数学的な意味

二つの偶数の和は偶数です。

### 使用例

整数 a, b に対しゴールが `IsEven (a + b)` のとき、次のように書けます。

```lean
apply even_add
```

`IsEven a` と `IsEven b` を示します。

変数や仮定の名前は例です。実際のゴールに合わせて読み替えてください。
-/
TheoremDoc even_add as "偶数どうしの和は偶数（even_add）"

World "ParityInequalitiesSets"
Level 1
Title "偶数どうしの和は偶数"

Introduction "
### 二つの仮定を使う
`ha : IsEven a` と `hb : IsEven b` は、`a` と `b` がそれぞれ偶数であるという仮定です。偶数はある整数を2倍した数なので、二つの仮定から `a = 2 * m` と `b = 2 * n` のような等式が得られます。整数 `m` と `n` はそれぞれの仮定から取り出します。

ゴールは `a + b` もある整数を2倍した数になることです。足し算の両方の項にある2をまとめると、どんな整数を選べるか考えましょう。
"

/-- 偶数 `a` と偶数 `b` の和 `a + b` が偶数であることを示してください。 -/
Statement even_add (a b : ℤ)
    (ha : IsEven a) (hb : IsEven b) :
    IsEven (a + b) := by
  Hint "まず `rcases {ha} with ⟨m, hm⟩` で、`a` を2倍の形で書くための整数 `m` と等式 `hm` を取り出しましょう。"
  rcases ha with ⟨m, hm⟩
  Hint "次は `b` について同じことをします。`rcases {hb} with ⟨n, hn⟩` で整数 `n` と等式 `hn` を取り出しましょう。"
  rcases hb with ⟨n, hn⟩
  Hint "`unfold IsEven` で偶数の定義を開き、和を2倍の形で書くための整数を選ぶゴールにしましょう。"
  unfold IsEven
  Hint "`{hm}` と `{hn}` によると、`a + b` は `2 * {m} + 2 * {n}` です。2をくくると `2 * ({m} + {n})` になるので、`use {m} + {n}` で和を指定しましょう。"
  use m + n
  Hint "`rw [{hm}, {hn}]` と書くと、二つの等式を順に使って `a` と `b` を置き換えられます。"
  rw [hm, hn]
  Hint "最後は足し算と掛け算の等式です。`ring` で両辺を整理しましょう。"
  ring

Conclusion "偶数を一つずつ2倍の形に書くと、和も二つの整数の和を2倍した数になりました。"
