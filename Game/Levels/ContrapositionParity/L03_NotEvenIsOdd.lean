import Game.Doc.ContrapositionParity


/--
**Leanでの定理名：** `not_even_is_odd`

### 数学的な意味

偶数でない整数は奇数です。

### 使用例

整数 n に対しゴールが `IsOdd n` のとき、次のように書けます。

```lean
apply not_even_is_odd
```

`¬ IsEven n` を示します。

変数や仮定の名前は例です。実際のゴールに合わせて読み替えてください。
-/
TheoremDoc not_even_is_odd as "偶数でない整数は奇数（not_even_is_odd）"

World "ContrapositionParity"
Level 3
Title "偶数でない整数は奇数"

Introduction "
整数 `n` が偶数でないという仮定 `hn : ¬ IsEven n` から、`n` が奇数だと示します。第4回で使った `Int.even_or_odd' n` によって、`n = 2 * k` の場合と `n = 2 * k + 1` の場合に分けられます。

偶数の場合には、偶数だという証明と、偶数でないという仮定が同時にあります。`have ... := by ...` で「偶数である」を明示的に示したあと、既習の `contradiction` で矛盾を見つけましょう。奇数の場合は、定義を開き、得られた整数を `use` で指定します。この問題では `use k` の後、すでにある等式の仮定によって残りのゴールも自動で閉じられます。
"

/-- 整数 `n` が偶数でないという仮定から、`n` が奇数であることを示してください。 -/
Statement not_even_is_odd (n : ℤ)
    (hn : ¬ IsEven n) : IsOdd n := by
  Hint (strict := true) "`rcases Int.even_or_odd' {n} with ⟨k, hk⟩` で、整数 `k` と、偶数または奇数の形を表す仮定 `hk` を取り出しましょう。"
  rcases Int.even_or_odd' n with ⟨k, hk⟩
  Hint "`rcases {hk} with heven | hodd` で、二つの式の場合に分けましょう。"
  rcases hk with heven | hodd
  Hint (strict := true) "最初は `{heven}` により `{n} = 2 * {k}` が分かる場合です。補助命題は証明と一緒に入力します。`have he : IsEven {n} := by unfold IsEven; use {k}` と書きましょう。完了すると名前の付いた事実を元のゴールで利用できます。"
  have he : IsEven n := by unfold IsEven; use k
  Hint "いま `{he} : IsEven {n}` と `{hn} : ¬ IsEven n` がそろいました。`contradiction` で矛盾を確認しましょう。"
  contradiction
  Hint "次は奇数の形の場合です。`unfold IsOdd` で奇数の定義を開きましょう。"
  unfold IsOdd
  Hint "`{hodd}` に使われている整数 `{k}` を証人に選びましょう。"
  use k

Conclusion "偶数の形の場合には `he : IsEven n` と `hn : ¬ IsEven n` が矛盾し、奇数の形の場合には定義に合う整数 `k` を選べました。`contradiction` は仮定の明らかな矛盾を検出し、`unfold` は定義を開き、`use` は証人を指定します。この問題では、証人を指定すると、残った等式が既存の仮定から自動的に解決されます。"
