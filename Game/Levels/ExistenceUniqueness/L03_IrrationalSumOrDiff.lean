import Game.Doc.EquivalenceSets
import Game.Levels.ContradictionIrrationality.L05_SqrtTwoIrrational

World "ExistenceUniqueness"
Level 3
Title "平方根を足した数と引いた数の少なくとも一方は無理数"

Introduction "
### どちらが成立するかを決めずに証明する
実数 `x` について、`x + Real.sqrt 2` と `x - Real.sqrt 2` の少なくとも一方が無理数であることを示します。 `∨` は「または」を表し、両方が無理数である場合も含みます。

`x + Real.sqrt 2` が無理数なら、左側が成り立ちます。有理数なら、右側はどうなるでしょうか。どちらの場合かを個々の `x` について判定せず、どちらの仮定からもゴールを導きます。これが**非構成的な存在証明**の一例です。

第6回で示したとおり、`Real.sqrt 2` は無理数です。 `ℚ` は有理数の型で、有理数 `p` を実数の式に入れるには `(p : ℝ)` と書きます。
"

/-- `x + Real.sqrt 2` と `x - Real.sqrt 2` の少なくとも一方が無理数であることを示してください。 -/
Statement (x : ℝ) :
    Irrational (x + Real.sqrt 2) ∨
    Irrational (x - Real.sqrt 2) := by
  Hint (hidden := true) "左側の命題の真偽で `by_cases h₁ : Irrational ({x} + Real.sqrt 2)` と場合分けできます。"
  by_cases h₁ : Irrational (x + Real.sqrt 2)
  · exact Or.inl h₁
  · right
    intro h₂
    Hint (hidden := true) "二つの式が有理数なら、`exists_rat_of_not_irrational` でそれぞれを有理数として表せます。差を取ると何が残るでしょうか。"
    obtain ⟨p, hp⟩ := exists_rat_of_not_irrational h₁
    obtain ⟨q, hq0⟩ := h₂
    have hq : x - Real.sqrt 2 = (q : ℝ) := hq0.symm
    Hint (hidden := true) "等式 `{hp}` と `{hq}` を引き算すると `Real.sqrt 2` を有理数 `({p} - {q}) / 2` として表せます。`push_cast` で実数への変換が引き算と割り算の内側に移り、計算した等式が使えます。"
    have hsqrt : Real.sqrt 2 = (((p - q) / 2 : ℚ) : ℝ) := by
      push_cast
      linarith only [hp, hq]
    Hint (hidden := true) "`{hsqrt}` は `Real.sqrt 2` が有理数と等しいという主張です。第6回の `irrational_sqrt_two_custom` と矛盾することを示しましょう。"
    exact (irrational_sqrt_two_custom.ne_rat ((p - q) / 2)) hsqrt

NewTactic push_cast

Conclusion "
### 紙に書くとき
> x + √2 が無理数なら主張は成り立つ。これが有理数の場合、x − √2 も有理数だと仮定すると、二つの差 2√2 が有理数になる。従って √2 も有理数となり矛盾する。よって x − √2 は無理数である。

どちらの場合かを決めず、各場合に少なくとも一方が無理数になることを示しました。
"
