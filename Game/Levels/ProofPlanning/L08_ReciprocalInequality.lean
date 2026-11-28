import Game.Doc.ProofPlanning

/-- `div_nonneg ha hb` は、分子と分母が非負なら商も非負であることを示します。 -/
TheoremDoc div_nonneg as "非負な数の商は非負"

World "ProofPlanning"
Level 9
Title "逆数との和を2と比べ、等号の条件を示す"

Introduction "
正の実数 `x` と、その逆数 `1 / x` を足すと2以上になります。今回は、和がちょうど2になる条件も示しましょう。

和から2を引き、分母をそろえてみましょう。その差が0以上になる理由と、ちょうど0になる場合を、同じ式から読み取れます。
"

/-- 逆数との和は2以上であり、等号が成り立つのは `x = 1` の場合であると示してください。 -/
Statement (x : ℝ) (hx : 0 < x) :
    2 ≤ x + 1 / x ∧ (x + 1 / x = 2 ↔ x = 1) := by
  Hint (hidden := true) "分母をそろえて2を引くと、分子が平方の形になります。分母を払うには、正の数が0でないことを使いましょう。"
  have hx0 : x ≠ 0 := by linarith only [hx]
  have hid : x + 1 / x = 2 + (x - 1) ^ 2 / x := by
    field_simp [hx0]
    ring
  rw [hid]
  have hn : 0 ≤ (x - 1) ^ 2 / x :=
    div_nonneg (sq_nonneg (x - 1)) (le_of_lt hx)
  constructor
  · linarith only [hn]
  · constructor
    · intro heq
      Hint (hidden := true) "和が2なら、余分に足した項は0です。分母を払うと、平方が0になります。"
      have hd : (x - 1) ^ 2 / x = 0 := by linarith only [heq]
      have hs : (x - 1) ^ 2 = 0 := by
        field_simp [hx0] at hd
        simpa using hd
      rw [pow_two] at hs
      rcases mul_eq_zero.mp hs with h | h
      · linarith only [h]
      · linarith only [h]
    · intro heq
      rw [heq]
      norm_num

NewTheorem div_nonneg

Conclusion "
紙では、x + 1/x − 2 = (x − 1)²/x と整理します。分子は平方で0以上、分母は正なので差は非負です。差が0になるのは分子が0になるときで、これは x = 1 と同値です。

等式の分母を払うには x≠0 で十分です。一方、商の非負性を示す箇所では分母が正であることを使いました。平方が0なら、零積の性質から x−1=0 となります。
"
