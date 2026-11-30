import Game.Doc.Quantifiers

-- Flat Proof: allow one-step auxiliary goals in both Statement and Runner.
set_option linter.oldObtain false

World "Quantifiers"
Level 7
Title "すべての実数が0以上というわけではない"

Introduction "
### 「すべて」の否定と反例
`∀ x : ℝ, 0 ≤ x` は「すべての実数 `x` は0以上」という主張です。この主張が成り立たないと示すには、0以上にならない実数を一つ示せば十分です。一般的な主張に当てはまらない例を**反例**と呼びます。

### 全称命題を仮定して反例を当てはめる
`intro hall` と書き、すべての実数が0以上だと仮定します。反例として `-1` を選ぶと、仮定から `0 ≤ -1` が導かれますが、これは成り立ちません。

Leanでは `(0 : ℝ)` と書くと、数字の `0` を**実数型 `ℝ` の値**として指定できます。今回は `0 ≤ (-1 : ℝ)` という補助命題を置きます。`obtain ...` の後で `apply hall` と書けば、全称命題を反例の `-1` に適用できます。
"

/-- 0以上にならない実数があることを使い、すべての実数が0以上であるという主張を否定してください。 -/
Statement : ¬ (∀ x : ℝ, 0 ≤ x) := by
  intro hall
  Hint "反例は `-1` です。`obtain hbad : (0 : ℝ) ≤ -1` で補助命題を置き、次の手で `apply {hall}` を使いましょう。"
  obtain hbad : (0 : ℝ) ≤ -1
  apply hall
  Hint "`{hbad}` の両辺は数だけなので、`norm_num at {hbad}` で計算すると矛盾を示せます。"
  norm_num at hbad

  -- Lean4Game checks the `Not` keyword of `push Not` against the tactic inventory.
  /-- `push Not` の `Not` は、内側に移す対象が否定であることを指定します。 -/

TacticDoc «Not»
NewTactic push
NewHiddenTactic «Not»

Conclusion "
一つの反例を示して、すべての実数が0以上だという主張を否定できました。

このように、**全称命題の否定には、具体的な反例を一つ示す方法**があります。なお、`push Not` という別のタクティクは、量化記号の内側へ否定を移すときに使えます（この問題の模範解答では使いません）。次の問題では、反例が全称命題を否定できる理由を、一般の条件 `P` について証明します。第11問では `push Not` を実際に使います。
"
