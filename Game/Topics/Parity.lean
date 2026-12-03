import Game.Topics.Even

def IsOdd (n : ℤ) : Prop :=
  ∃ k : ℤ, n = 2 * k + 1

/--
**Leanでの定義名：** `IsOdd`

### 数学的な意味

`IsOdd n` は、整数 `n` を `2 * k + 1` と書ける整数 `k` が存在するという命題です。

### 使用例

整数 n に対しゴールが `IsOdd n` のとき、次のように書けます。

```lean
unfold IsOdd
```

`∃ k : ℤ, n = 2 * k + 1` に変わります。

変数や仮定の名前は例です。実際のゴールに合わせて読み替えてください。
-/
DefinitionDoc IsOdd as "奇数の定義（IsOdd）"
