import Game.Metadata

def IsEven (n : ℤ) : Prop :=
  ∃ k : ℤ, n = 2 * k

/--
**Leanでの定義名：** `IsEven`

### 数学的な意味

`IsEven n` は、整数 `n` を `2 * k` と書ける整数 `k` が存在するという命題です。

### 使用例

整数 n に対しゴールが `IsEven n` のとき、次のように書けます。

```lean
unfold IsEven
```

`∃ k : ℤ, n = 2 * k` に変わります。仮定 `hn : IsEven n` なら `rcases hn with ⟨k, hk⟩` で証人と等式を取り出せます。

変数や仮定の名前は例です。実際のゴールに合わせて読み替えてください。
-/
DefinitionDoc IsEven as "偶数の定義（IsEven）"
