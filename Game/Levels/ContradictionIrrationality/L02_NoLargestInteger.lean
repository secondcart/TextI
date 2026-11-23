import Game.Doc.ContradictionIrrationality

/-- すべての整数以上になる整数は存在しません。 -/
TheoremDoc no_largest_integer as "最大の整数は存在しない"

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
  Hint "`{hM}` に `{M} + 1` を渡します。`have hbad : {M} + 1 ≤ {M} := {hM} ({M} + 1)` と書き、その結果に名前をつけましょう。"
  have hbad : M + 1 ≤ M := hM (M + 1)
  Hint "`{M} + 1` は `{M}` より大きいので、`{hbad}` は成り立ちません。整数の不等式の矛盾を `omega` で示しましょう。"
  omega

Conclusion "最大だと仮定した整数より1大きい整数を作り、矛盾を示しました。"
