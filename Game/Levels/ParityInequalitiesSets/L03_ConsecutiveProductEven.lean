import Game.Doc.ParityInequalitiesSets

/--
**Leanでの定理名：** `consecutive_product_even`

### 数学的な意味

連続する二つの整数の積は偶数です。

### 使用例

整数 n に対しゴールが `IsEven (n * (n + 1))` のとき、次のように書けます。

```lean
exact consecutive_product_even n
```

ゴールが閉じます。

変数や仮定の名前は例です。実際のゴールに合わせて読み替えてください。
-/
TheoremDoc consecutive_product_even as "連続する整数の積は偶数（consecutive_product_even）"

World "ParityInequalitiesSets"
Level 3
Title "連続する二つの整数の積は偶数"

Introduction "
### 偶数の場合と奇数の場合に分ける
整数を2で割った余りは0または1です。この除法の性質によって場合分けに漏れがないことが保証されます。どの整数 `n` も、ある整数 `k` を使って `2 * k` または `2 * k + 1` と書けます。前者は偶数、後者は奇数です。`Int.even_or_odd' n` は、次の命題を証明する定理です。

```lean
∃ k : ℤ, n = 2 * k ∨ n = 2 * k + 1
```

最初の `rcases` では、`∃` から整数 `k` と仮定 `hk` を取り出します。次の `rcases` では、`hk` にある `∨` を使い、偶数の場合と奇数の場合に分けます。**存在する整数を取り出す操作**と、**「または」で場合分けする操作**を区別してみましょう。

`n = 2 * k` なら、積 `n * (n + 1)` は `2 * (k * (n + 1))` と書けます。`n = 2 * k + 1` なら、`n + 1 = 2 * (k + 1)` なので、積は `2 * (n * (k + 1))` と書けます。それぞれの場合に、2をくくった整数を選びましょう。
"

/-- 連続する整数 `n` と `n + 1` の積が偶数であることを示してください。 -/
Statement consecutive_product_even (n : ℤ) :
    IsEven (n * (n + 1)) := by
  Hint (strict := true) "`rcases Int.even_or_odd' {n} with ⟨k, hk⟩` で整数 `k` と、偶数か奇数の形であることを示す `hk` を取り出しましょう。"
  rcases Int.even_or_odd' n with ⟨k, hk⟩
  Hint "`{hk}` は `∨` を含む仮定です。`rcases {hk} with heven | hodd` で二つの場合に分けましょう。"
  rcases hk with heven | hodd
  Hint "まず `{heven}` を使える場合です。`unfold IsEven` で積を2倍の形に書くゴールにしましょう。"
  unfold IsEven
  Hint "`{n} = 2 * {k}` なので、積は `(2 * {k}) * ({n} + 1)` と書けます。2をくくった `use {k} * ({n} + 1)` で整数を指定しましょう。"
  use k * (n + 1)
  Hint "`rw [{heven}]` で `n` を偶数の式に置き換えましょう。"
  rw [heven]
  Hint "`ring` で、2をくくった形が元の積と等しいことを確かめましょう。"
  ring
  Hint "次は `{hodd}` を使える場合です。ここでも `unfold IsEven` で偶数の定義を開きましょう。"
  unfold IsEven
  Hint "`{n} = 2 * {k} + 1` なので、`{n} + 1` は `2 * ({k} + 1)` です。積の2を除いた `use {n} * ({k} + 1)` で整数を指定しましょう。"
  use n * (k + 1)
  Hint "`rw [{hodd}]` で `n` を奇数の式に置き換えましょう。"
  rw [hodd]
  Hint "残りの等式も `ring` で確かめられます。"
  ring

NewTheorem Int.even_or_odd'

Conclusion "最初の `rcases` は存在する整数 `k` を取り出し、次の `rcases` は偶数・奇数の場合分けを行いました。`n` が偶数なら `n` から、奇数なら `n + 1 = 2 * (k + 1)` から2をくくることで、どちらの場合も積が偶数だと示せました。"
