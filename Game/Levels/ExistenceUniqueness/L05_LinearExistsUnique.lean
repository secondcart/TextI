import Game.Doc.EquivalenceSets


/--
**Leanでの定理名：** `linear_exists_unique`

### 数学的な意味

`a ≠ 0` のとき、実数の方程式 `a * x + b = 0` の解はただ一つです。

### 使用例

実数 a, b に対しゴールが `∃! x : ℝ, a * x + b = 0` のとき、次のように書けます。

```lean
apply linear_exists_unique
```

`a ≠ 0` を示します。

変数や仮定の名前は例です。実際のゴールに合わせて読み替えてください。
-/
TheoremDoc linear_exists_unique as "一次方程式の解の存在と一意性（linear_exists_unique）"

World "ExistenceUniqueness"
Level 5
Title "一次方程式の解はただ一つ"

Introduction "
### 存在と一意性
`∃! x : ℝ, a * x + b = 0` は、「この等式を満たす実数 `x` がただ一つ存在する」という意味です。証明には、まず等式を満たす値を一つ示し、次に等式を満たす任意の値 `y` が選んだ値と等しいことを示します。後半を**一意性**と呼びます。

方程式を `a * x = -b` と整理すると、候補は `-b / a` です。`ha : a ≠ 0` があるので、`a` を分母にして式を整理でき、両辺に共通する因子 `a` を消すこともできます。

前問で使った `refine` と `intro` を、少し複雑な例に応用します。

ここでは新しく `field_simp [ha]` を使います。分母の `a` が0ではないという `ha` を用いて、**分母を払って等式を整理する**タクティクです。その後の多項式の計算には既習の `ring` を使います。

一意性には `mul_left_cancel₀` という定理を使います。`a ≠ 0` かつ `a * y = a * z` なら `y = z`、すなわち0でない数を掛けた等式では共通の因子を消せる、という内容です。
"

/-- `a ≠ 0` のとき、`a * x + b = 0` を満たす実数 `x` がただ一つ存在することを示してください。 -/
Statement linear_exists_unique
    (a b : ℝ) (ha : a ≠ 0) :
    ∃! x : ℝ, a * x + b = 0 := by
  Hint (hidden := true) (strict := true) "解の候補は `-{b} / {a}` です。補助命題は証明と一緒に入力します。`have hx : {a} * (-{b} / {a}) + {b} = 0 := by field_simp [{ha}]; ring` と書きましょう。完了すると名前の付いた事実を元のゴールで利用できます。"
  have hx : a * (-b / a) + b = 0 := by field_simp [ha]; ring
  Hint (hidden := true) "前問と同様、`refine ⟨-{b} / {a}, {hx}, ?_⟩` で存在を示し、一意性を残しましょう。"
  refine ⟨-b / a, hx, ?_⟩
  Hint (hidden := true) "`intro y hy` で任意の解 `y` と方程式を満たすという仮定を受け取ります。"
  intro y hy
  Hint (hidden := true) (strict := true) "`{hy}` と `{hx}` の両辺には同じ `{b}` が足されています。これらから `{a} * {y} = {a} * (-{b} / {a})` を `linarith` で示しましょう。補助命題は証明と一緒に入力します。`have hmul : {a} * {y} = {a} * (-{b} / {a}) := by linarith only [{hy}, {hx}]` と書きましょう。完了すると名前の付いた事実を元のゴールで利用できます。"
  have hmul : a * y = a * (-b / a) := by linarith only [hy, hx]
  Hint (hidden := true) "`a ≠ 0` なので共通の因子を消せます。`apply mul_left_cancel₀ {ha}` を行うと、残るゴールは `hmul` と同じ等式になります。"
  apply mul_left_cancel₀ ha
  exact hmul

NewTheorem mul_left_cancel₀
NewTactic field_simp

Conclusion "候補 `-b / a` を代入すると、確かに `a * x + b = 0` を満たします（存在）。また、別の解 `y` があれば `a * y = a * (-b / a)` が成り立つため、`a ≠ 0` を使って共通因子を消し、`y = -b / a` と分かります（一意性）。

`field_simp` は分数式を整理するための新しい道具でした。`mul_left_cancel₀` は `apply` で使い、残った前提を `exact hmul` で渡しました。"
