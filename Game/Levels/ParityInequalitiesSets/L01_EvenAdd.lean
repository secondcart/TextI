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
`ha : IsEven a` と `hb : IsEven b` は、`a` と `b` がそれぞれ偶数であるという仮定です。偶数はある整数を2倍した数なので、二つの仮定から `a = 2 * m` と `b = 2 * n` のような等式が得られます。整数 `m` と `n` はそれぞれの仮定から取り出します。別々の文字を使うのは、値が異なると仮定するためではなく、同じ値だと決めつけないためです。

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

NewTactic «show»

Conclusion "偶数を一つずつ2倍の形に書くと、和も二つの整数の和を2倍した数になりました。

### 読みやすい証明を書く：`show`
`show 命題` は、定義上その命題と一致するゴールを選び、指定した形で明示するタクティクです。ゴールと同じ式を書いても、コードだけを読む人にこれから何を示すかを伝えられます。また、定義上等しい形にゴールを書き換えるためにも使えます。

今回の証明では、次のように `use m + n` の直後に `show` を加えても構いません。

```lean
rcases ha with ⟨m, hm⟩
rcases hb with ⟨n, hn⟩
unfold IsEven
use m + n
show a + b = 2 * (m + n)
rw [hm, hn]
ring
```

`show` 自体は等式を証明するわけではありません。続く `rw` が二つの仮定を代入し、`ring` が式を整理します。今回の模範解答では `show` を省いていますが、証明の目的を明記したいときは使えます。

見本を閉じて、紙でも証人の選び方、代入の根拠、2をくくる計算を説明できるか確認しましょう。"
