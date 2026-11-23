import Game.Levels.Counterexamples.L05_NonnegativeSquareInjective

/-- 2乗すると3になる正の実数が二つあれば、その二つは等しくなります。 -/
TheoremDoc positive_square_three_at_most_one as "2乗が3になる正の実数は高々一つ"

World "Counterexamples"
Level 9
Title "一意性から分かる範囲を確かめる"

Introduction "
### 「高々一つ」と「ただ一つ」
> **主張**　2乗すると3になる正の実数がただ一つ存在する。
>
> **議論**　条件を満たす実数を二つ取ると、2乗が等しく、どちらも正なので二つの数は等しい。ゆえに解はただ一つある。

この問題では、議論の前半を確かめます。任意の二つの候補が等しいと示せば、候補の数は0個か1個です。次の問題で候補を実際に一つ示し、存在を確かめます。
"

/-- 2乗すると3になる正の実数が二つあれば、その二つが等しいことを示してください。 -/
Statement positive_square_three_at_most_one (x y : ℝ)
    (hx : 0 < x ∧ x ^ 2 = 3) (hy : 0 < y ∧ y ^ 2 = 3) : x = y := by
  Hint "第6問で、平方が等しい非負の実数は等しいと示しました。`apply nonneg_eq_of_sq_eq_custom` で必要な三つの条件を確認します。"
  apply nonneg_eq_of_sq_eq_custom
  · Hint "`{hx}.1` は正であることを表します。`linarith only [{hx}.1]` で0以上であることを示します。"
    linarith only [hx.1]
  · linarith only [hy.1]
  · Hint "`{hx}.2` と `{hy}.2` により、どちらの平方も3です。`rw [{hx}.2, {hy}.2]` を使います。"
    rw [hx.2, hy.2]

Conclusion "任意の候補を二つ取ると一致することを示しました。次は実際に条件を満たす数を示します。"
