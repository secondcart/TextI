import Game.Levels.Counterexamples.L06_NonnegativeSquareInjective

/--
**Leanでの定理名：** `positive_square_three_at_most_one`

### 数学的な意味

2乗すると3になる正の実数が二つあれば、その二つは等しくなります。

### 使用例

実数 x, y に対しゴールが `x = y` のとき、次のように書けます。

```lean
apply positive_square_three_at_most_one
```

`0 < x ∧ x ^ 2 = 3` と `0 < y ∧ y ^ 2 = 3` を示します。

変数や仮定の名前は例です。実際のゴールに合わせて読み替えてください。
-/
TheoremDoc positive_square_three_at_most_one as "2乗が3になる正の実数は高々一つ（positive_square_three_at_most_one）"

World "Counterexamples"
Level 9
Title "一意性から分かる範囲を確かめる"

Introduction "
### 「高々一つ」と「ただ一つ」
> **主張**　2乗すると3になる正の実数がただ一つ存在する。
>
> **議論**　条件を満たす実数を二つ取ると、2乗が等しく、どちらも正なので二つの数は等しい。ゆえに解はただ一つある。

この問題では、議論の前半を確かめます。任意の二つの候補が等しいと示せば、候補の数は0個か1個です。次の問題で候補を実際に一つ示し、存在を確かめます。

### 解の存在を別に考える
実数について `x ^ 2 = -1` を考えましょう。解が一つもなくても「条件を満たす任意の二つの解は等しい」は真です。この主張だけでは解が存在することは示せません。
"

/-- 2乗すると3になる正の実数が二つあれば、その二つが等しいことを示してください。 -/
Statement positive_square_three_at_most_one (x y : ℝ)
    (hx : 0 < x ∧ x ^ 2 = 3) (hy : 0 < y ∧ y ^ 2 = 3) : x = y := by
  Hint "`{hx}` と `hy` はそれぞれ「正であること」と「平方が3であること」の組です。`rcases {hx} with ⟨hxpos, hxsq⟩` と `rcases hy with ⟨hypos, hysq⟩` で条件を分けましょう。"
  rcases hx with ⟨hxpos, hxsq⟩
  rcases hy with ⟨hypos, hysq⟩
  Hint "第6問で示した `nonneg_eq_of_sq_eq_custom` を `apply` すると、非負性の二つのゴールと、平方の等式のゴールが現れます。"
  apply nonneg_eq_of_sq_eq_custom
  Hint "`0 < x` という仮定 `{hxpos}` から `0 ≤ x` を示します。`linarith only [{hxpos}]` を使いましょう。"
  linarith only [hxpos]
  Hint "同様に、`{hypos}` から `0 ≤ y` を示しましょう。"
  linarith only [hypos]
  Hint "`{hxsq}` と `{hysq}` により、どちらの平方も3です。`rw [{hxsq}, {hysq}]` で書き換えましょう。"
  rw [hxsq, hysq]

NewTheorem nonneg_eq_of_sq_eq_custom

Conclusion "任意の候補を二つ取ると一致することを示しました。これは『高々一つ』という一意性の証明です。次は実際に条件を満たす数を示し、存在も証明します。

### 振り返り
解が0個の場合にも、任意の二つの解が等しいという条件は成立します。ちょうど一つあるというには存在を別に示しましょう。
"
