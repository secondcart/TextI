import Game.Metadata

def MultipleOf (m n : ℤ) : Prop :=
  ∃ k : ℤ, n = m * k

/--
**Leanでの定義名：** `MultipleOf`

### 数学的な意味

`MultipleOf m n` は、`n` が `m` の倍数だという命題です。`n = m * k` を満たす整数 `k` が存在することを表します。

### 使用例

整数 m, n に対しゴールが `MultipleOf m n` のとき、次のように書けます。

```lean
unfold MultipleOf
```

`∃ k : ℤ, n = m * k` に変わります。

変数や仮定の名前は例です。実際のゴールに合わせて読み替えてください。
-/
DefinitionDoc MultipleOf as "倍数の定義（MultipleOf）"
