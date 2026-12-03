import Game.Doc.ProofPlanning


/--
**Leanでの定理名：** `div_nonneg`

### 数学的な意味

`div_nonneg ha hb` は、Lean の実数では分子と分母が非負なら商も非負であることを示します。通常の数学では0による除算を定義しませんが、Lean の実数では `x / 0 = 0` と定めています。通常の分数として扱うには分母が0でないことを別に確認します。

### 使用例

実数 a, b に対しゴールが `0 ≤ a / b` のとき、次のように書けます。

```lean
apply div_nonneg
```

`0 ≤ a` と `0 ≤ b` を示します。

変数や仮定の名前は例です。実際のゴールに合わせて読み替えてください。
-/
TheoremDoc div_nonneg as "非負な数の商は非負（div_nonneg）"

World "ProofPlanning"
Level 9
Title "逆数との和を2と比べ、等号の条件を示す"

Introduction "
正の実数 `x` と、その逆数 `1 / x` を足すと2以上になります。今回は、和がちょうど2になる条件も示しましょう。

和から2を引き、分母をそろえてみましょう。その差が0以上になる理由と、ちょうど0になる場合を、同じ式から読み取れます。

五つの手順で方針を立てましょう。結論は論理積です。不等式と等号成立条件の同値を両方示す必要があります。同値にはさらに二つの向きがあります。共通の途中式を先に作ると、両方で使えます。

今回は `x > 0` なので分母は0ではありません。通常の数学では0で割ることはできません。Lean の実数では `x / 0 = 0` と定められていますが、分母を払う計算では今回のように `x ≠ 0` を確かめます。
"

/-- 逆数との和は2以上であり、等号が成り立つのは `x = 1` の場合であると示してください。 -/
Statement (x : ℝ) (hx : 0 < x) :
    2 ≤ x + 1 / x ∧ (x + 1 / x = 2 ↔ x = 1) := by
  Hint (hidden := true) (strict := true) "分母をそろえて2を引くと、分子が平方の形になります。分母を払うには、正の数が0でないことを使いましょう。補助命題は証明と一緒に入力します。`have hx0 : {x} ≠ 0 := by linarith only [{hx}]` と書きましょう。完了すると名前の付いた事実を元のゴールで利用できます。"
  have hx0 : x ≠ 0 := by linarith only [hx]
  Hint (hidden := true) (strict := true) "紙では x+1/x−2=(x²−2x+1)/x=(x−1)²/x と変形できます。したがって元の和は 2+(x−1)²/x です。この等式に名前を付けて、`field_simp` に分母が0でない証明 `{hx0}` を渡し、`ring` で整理しましょう。補助命題は証明と一緒に入力します。`have hid : {x} + 1 / {x} = 2 + ({x} - 1) ^ 2 / {x} := by field_simp [{hx0}]; ring` と書きましょう。完了すると名前の付いた事実を元のゴールで利用できます。"
  have hid : x + 1 / x = 2 + (x - 1) ^ 2 / x := by field_simp [hx0]; ring
  Hint (hidden := true) "`rw [{hid}]` で、論理積の不等式側と等号成立条件側の両方に現れる元の和を同じ式に置き換えます。"
  rw [hid]
  Hint (hidden := true) (strict := true) "ゴールは `2 ≤ 2 + ({x} - 1) ^ 2 / {x} ∧ (2 + ({x} - 1) ^ 2 / {x} = 2 ↔ {x} = 1)` という形です（変数名は画面に合わせます）。平方は非負で、分母は正です。`div_nonneg` に分子と分母の非負性を渡し、余分に足した項が非負であることを示します。"
  have hn : 0 ≤ (x - 1) ^ 2 / x := div_nonneg (sq_nonneg (x - 1)) (le_of_lt hx)
  Hint (hidden := true) "準備した商の非負性 `{hn}` を使って不等式を示し、次に等号成立条件を二方向に分けます。`constructor` で論理積を分けましょう。"
  constructor
  linarith only [hn]
  constructor
  intro heq
  Hint (hidden := true) (strict := true) "和が2なら、余分に足した項は0です。分母を払うと、平方が0になります。補助命題は証明と一緒に入力します。`have hd : ({x} - 1) ^ 2 / {x} = 0 := by linarith only [{heq}]` と書きましょう。完了すると名前の付いた事実を元のゴールで利用できます。"
  have hd : (x - 1) ^ 2 / x = 0 := by linarith only [heq]
  Hint (hidden := true) (strict := true) "分母が0でないので、商が0なら分子が0です。`field_simp` で商が0という仮定 `{hd}` の分母を払い、必要なら `simpa using` で得られた式を使います。補助命題は証明と一緒に入力します。`have hs : ({x} - 1) ^ 2 = 0 := by field_simp [{hx0}] at {hd}; simpa using {hd}` と書きましょう。完了すると名前の付いた事実を元のゴールで利用できます。"
  have hs : (x - 1) ^ 2 = 0 := by field_simp [hx0] at hd; simpa using hd
  Hint (hidden := true) (strict := true) "手元の等式や定理を使って書き換えましょう。`rw [pow_two] at {hs}` と入力します。"
  rw [pow_two] at hs
  rcases mul_eq_zero.mp hs with h | h
  linarith only [h]
  linarith only [h]
  intro heq
  Hint (hidden := true) "逆向きは x=1 を仮定しています。現在の等式にこの値を代入し、数値計算で確かめましょう。"
  rw [heq]
  norm_num

NewTheorem div_nonneg

Conclusion "
紙では、x + 1/x − 2 = (x − 1)²/x と整理します。分子は平方で0以上、分母は正なので差は非負です。差が0になるのは分子が0になるときで、これは x = 1 と同値です。

等式の分母を払うには x≠0 で十分です。一方、商の非負性を示す箇所では分母が正であることを使いました。平方が0なら、零積の性質から x−1=0 となります。逆に x=1 なら 1+1/1=2 なので等号が成り立ちます。

### 仮定の役割の答え合わせ
- 分母を払う：x≠0 を使う。
- 分子の平方の非負性：実数の平方は常に0以上。
- 商の非負性：今回は x>0 から得られる x≥0 を使う。
- 等号条件：商が0なら分子が0で、平方が0ならその数が0であることを使う。

`field_simp`、`ring`、`linarith` はこれらの途中式を確かめる道具です。どんな途中式を作るかは自分で決めます。
"
