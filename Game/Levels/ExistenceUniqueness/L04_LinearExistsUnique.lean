import Game.Doc.EquivalenceSets

/-- `a ≠ 0` のとき、実数の方程式 `a * x + b = 0` の解はただ一つです。 -/
TheoremDoc linear_exists_unique as "一次方程式の解の存在と一意性"

World "ExistenceUniqueness"
Level 4
Title "一次方程式の解はただ一つ"

Introduction "
### 存在と一意性
`∃! x : ℝ, a * x + b = 0` は、「この等式を満たす実数 `x` がただ一つ存在する」という意味です。証明には、まず等式を満たす値を一つ示し、次に等式を満たす任意の値 `y` が選んだ値と等しいことを示します。後半を**一意性**と呼びます。

方程式を `a * x = -b` と整理すると、候補は `-b / a` です。`ha : a ≠ 0` があるので、`a` を分母にして式を整理でき、両辺に共通する因子 `a` を消すこともできます。

Typewriter で複数行の `have … := by` を入力するときは、Ctrl+Enter で改行して内側を字下げします。まとまりを書き終わったら Enter で実行します。
"

/-- `a ≠ 0` のとき、`a * x + b = 0` を満たす実数 `x` がただ一つ存在することを示してください。 -/
Statement linear_exists_unique
    (a b : ℝ) (ha : a ≠ 0) :
    ∃! x : ℝ, a * x + b = 0 := by
  Hint "まず `-{b} / {a}` が等式を満たすことを確認します。`field_simp [{ha}]` で分母を払い、`ring` で等式を整理すると、次のように証明できます。

```lean
have hx : {a} * (-{b} / {a}) + {b} = 0 := by
  field_simp [{ha}]
  ring
```"
  have hx : a * (-b / a) + b = 0 := by
    field_simp [ha]
    ring
  Hint "`refine ⟨-{b} / {a}, {hx}, ?_⟩` で、選んだ値と等式の証明を渡しましょう。`?_` の部分が、解が一つしかないことを示すゴールとして残ります。"
  refine ⟨-b / a, hx, ?_⟩
  Hint "`intro y hy` で、任意の実数 `y` と、それが方程式を満たすという仮定 `hy` を受け取ります。"
  intro y hy
  Hint "`{hy}` と `{hx}` で、加えている `{b}` と右辺の0が同じです。二つの等式から次のように掛け算の部分が等しいと示せます。

```lean
have hmul : {a} * {y} = {a} * (-{b} / {a}) := by
  linarith [{hy}, {hx}]
```"
  have hmul : a * y = a * (-b / a) := by
    linarith [hy, hx]
  Hint "`{a}` は0ではないので、等式 `{hmul}` の両辺から左の因子を消せます。`exact mul_left_cancel₀ {ha} {hmul}` と書きましょう。名前の `₀` は `\\_0` と Tab で入力できます。"
  exact mul_left_cancel₀ ha hmul

NewTheorem mul_left_cancel₀

Conclusion "解を一つ見つけ、その方程式を満たすすべての値が見つけた解と等しいことを示しました。"
