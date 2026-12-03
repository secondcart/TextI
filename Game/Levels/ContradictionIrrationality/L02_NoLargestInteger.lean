import Game.Doc.ContradictionIrrationality


/--
**Leanでの定理名：** `no_largest_integer`

### 数学的な意味

すべての整数以上になる整数は存在しません。

### 使用例

ゴールが `¬ ∃ M : ℤ, ∀ n : ℤ, n ≤ M` のとき、次のように書けます。

```lean
exact no_largest_integer
```

ゴールが閉じます。

変数や仮定の名前は例です。実際のゴールに合わせて読み替えてください。
-/
TheoremDoc no_largest_integer as "最大の整数は存在しない（no_largest_integer）"

World "ContradictionIrrationality"
Level 2
Title "最大の整数は存在しない"

Introduction "
### 最大の整数があると仮定する
`∃ M : ℤ, ∀ n : ℤ, n ≤ M` は、すべての整数 `n` が `M` 以下になるような整数 `M` が存在するという主張です。この主張の否定を示すために、まずそのような `M` があると仮定しましょう。

`M + 1` も整数です。すべての整数が `M` 以下だという仮定を `M + 1` に使うと、`M + 1` が `M` 以下だという矛盾が生じます。
"

/-- 最大の整数が存在するという主張を否定してください。 -/
Statement no_largest_integer :
    ¬ ∃ M : ℤ, ∀ n : ℤ, n ≤ M := by
  Hint "`intro h` で、最大の整数が存在するという仮定を受け取りましょう。ゴールは `False` になります。"
  intro h
  Hint "`rcases {h} with ⟨M, hM⟩` で、整数 `M` と、どの整数も `M` 以下だという証明 `hM` を取り出しましょう。"
  rcases h with ⟨M, hM⟩
  Hint (strict := true) "`{hM}` はどの整数も `{M}` 以下という仮定です。補助命題は証明と一緒に入力します。`have hbad : {M} + 1 ≤ {M} := by apply {hM}` と書きましょう。完了すると名前の付いた事実を元のゴールで利用できます。"
  have hbad : M + 1 ≤ M := by apply hM
  Hint "`{M} + 1` は `{M}` より大きいので、`{hbad}` は成り立ちません。整数の不等式の矛盾を `omega` で示しましょう。"
  omega

Conclusion "最大だと仮定した整数 `M` より大きい整数 `M + 1` を選びました。`apply hM` は「すべての整数が `M` 以下」という仮定を、この具体的な整数に使います。その結果 `M + 1 ≤ M` が得られますが、これは整数の順序と矛盾します。"
