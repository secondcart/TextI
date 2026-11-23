import Game.Doc.ParityInequalitiesSets

/-- 連続する二つの整数の積は偶数です。 -/
TheoremDoc consecutive_product_even as "連続する整数の積は偶数"

World "ParityInequalitiesSets"
Level 3
Title "連続する二つの整数の積は偶数"

Introduction "
### 偶数の場合と奇数の場合に分ける
どの整数 `n` も、ある整数 `k` を使って `2 * k` または `2 * k + 1` と書けます。前者は偶数、後者は奇数です。`Int.even_or_odd' n` は、`n` がどちらかの形であることを表す証明です。

`n` が偶数なら、積 `n * (n + 1)` の `n` を2倍の形で書けます。`n` が奇数なら、次の整数 `n + 1` が偶数です。それぞれの場合に、積から2をくくった整数を選びましょう。
"

/-- 連続する整数 `n` と `n + 1` の積が偶数であることを示してください。 -/
Statement consecutive_product_even (n : ℤ) :
    IsEven (n * (n + 1)) := by
  Hint "`rcases Int.even_or_odd' n with ⟨k, hk⟩` で整数 `k` と、偶数か奇数の形であることを示す `hk` を取り出しましょう。"
  rcases Int.even_or_odd' n with ⟨k, hk⟩
  Hint "`{hk}` は `∨` を含む仮定です。`rcases {hk} with heven | hodd` で二つの場合に分けましょう。"
  rcases hk with heven | hodd
  · Hint "まず `{heven}` を使える場合です。`unfold IsEven` で積を2倍の形に書くゴールにしましょう。"
    unfold IsEven
    Hint "`n = 2 * {k}` なので、積は `(2 * {k}) * (n + 1)` と書けます。2をくくった `use {k} * (n + 1)` で整数を指定しましょう。"
    use k * (n + 1)
    Hint "`rw [{heven}]` で `n` を偶数の式に置き換えましょう。"
    rw [heven]
    Hint "`ring` で、2をくくった形が元の積と等しいことを確かめましょう。"
    ring
  · Hint "次は `{hodd}` を使える場合です。ここでも `unfold IsEven` で偶数の定義を開きましょう。"
    unfold IsEven
    Hint "`n = 2 * {k} + 1` なので、`n + 1` は `2 * ({k} + 1)` です。積の2を除いた `use n * ({k} + 1)` で整数を指定しましょう。"
    use n * (k + 1)
    Hint "`rw [{hodd}]` で `n` を奇数の式に置き換えましょう。"
    rw [hodd]
    Hint "残りの等式も `ring` で確かめられます。"
    ring

NewTheorem Int.even_or_odd'

Conclusion "`n` が偶数なら `n` から、`n` が奇数なら `n + 1` から2をくくり、どちらの場合も積が偶数だと示しました。"
