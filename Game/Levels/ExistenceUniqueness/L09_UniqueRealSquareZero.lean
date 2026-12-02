import Game.Doc.EquivalenceSets


World "ExistenceUniqueness"
Level 9
Title "解がちょうど一つある方程式"

Introduction "
今回は `x ^ 2 = 0` の実数解について、存在と一意性の両方を示します。まず実際に解になる値を一つ選び、その平方を計算しましょう。次に、その方程式を満たす任意の数が選んだ値と等しいことを示しましょう。
"

/-- `x ^ 2 = 0` を満たす実数 `x` がただ一つあることを示してください。 -/
Statement : ∃! x : ℝ, x ^ 2 = 0 := by
  Hint (hidden := true) "平方が0になる値を一つ選びます。一意性を示すときは平方を同じ数どうしの積として考え、その積が0になる条件を使いましょう。"
  refine ⟨0, ?_, ?_⟩
  norm_num
  intro y hy
  rw [pow_two] at hy
  Hint (hidden := true) (strict := true) "次に必要な補助命題を証明します。`have hor : {y} = 0 ∨ {y} = 0 := by apply mul_eq_zero.mp; exact {hy}` と入力しましょう。名前は自由に付けられます。"
  have hor : y = 0 ∨ y = 0 := by apply mul_eq_zero.mp; exact hy
  Hint (hidden := true) (strict := true) "仮定や定理から必要な情報を取り出します。例えば `rcases {hor} with hz | hz` と入力しましょう。新しく付ける名前は自由です。"
  rcases hor with hz | hz
  exact hz
  exact hz

Conclusion "
### 紙に書くとき
> 0 の平方は0である。逆に実数 y が y² = 0 を満たすなら yy = 0 だから、二つの因子の少なくとも一方は0である。どちらの因子も y なので y = 0 である。よって0が唯一の解である。

最初の文が存在を、続く文が一意性を示しています。

`rw [pow_two] at hy` で `y ^ 2` を `y * y` に変え、`mul_eq_zero.mp` によって `y = 0 ∨ y = 0` を得ました。二つの場合がまったく同じ命題なので、どちらの分岐も `exact hz` で終わります。
"
