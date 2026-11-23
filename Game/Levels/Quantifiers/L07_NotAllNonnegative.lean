import Game.Doc.Quantifiers

World "Quantifiers"
Level 7
Title "すべての実数が0以上というわけではない"

Introduction "
### 「すべて」の否定と反例
`∀ x : ℝ, 0 ≤ x` は「すべての実数 `x` は0以上」という主張です。この主張が成り立たないと示すには、0以上にならない実数を一つ示せば十分です。一般的な主張に当てはまらない例を**反例**と呼びます。

### 全称命題を仮定して反例を当てはめる
`intro hall` と書き、すべての実数が0以上だと仮定します。この仮定 `hall` に具体的な実数を渡すと、その実数が0以上であるという証明が得られます。
"

/-- 0以上にならない実数があることを使い、すべての実数が0以上であるという主張を否定してください。 -/
Statement : ¬ (∀ x : ℝ, 0 ≤ x) := by
  intro hall
  Hint "反例として負の数 `-1` を選び、`have hbad : (0 : ℝ) ≤ -1 := {hall} (-1)` と書きます。"
  have hbad : (0 : ℝ) ≤ -1 := hall (-1)
  Hint "`{hbad}` の両辺は数だけなので、`norm_num at {hbad}` で計算すると矛盾を示せます。"
  norm_num at hbad

-- Lean4Game checks the `Not` keyword of `push Not` against the tactic inventory.
/-- `push Not` の `Not` は、内側に移す対象が否定であることを指定します。 -/
TacticDoc «Not»
NewTactic push
NewHiddenTactic «Not»

Conclusion "
一つの反例を示して、すべての実数が0以上だという主張を否定できました。

量化記号の否定をまとめて書き換える `push Not` も使えます。`¬ (∀ x : ℝ, 0 ≤ x)` を、0以上ではない実数 `x` の存在に書き換えます。次の問題では、反例から全称命題の否定が従う理由を、仮定を一つずつ使って示します。
"
