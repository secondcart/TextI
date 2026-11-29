import Game.Levels.ComprehensiveReview.L01_SquareAddSelfEven

/-- どの整数 `n` についても、`n ^ 3 - n` は6の倍数です。 -/
TheoremDoc six_dvd_cube_sub_self as "整数の立方から元の数を引くと6の倍数"

World "ComprehensiveReview"
Level 15
Title "立方から元の数を引くと6の倍数になる"

Introduction "
### 立方と元の数の差
任意の整数 `n` について、差 `n ^ 3 - n` が6の倍数であることを示します。まず式の形から、これまでに示した性質を使えそうか考えましょう。途中で別の性質が必要になったら、その性質を補題として先に示すこともできます。

証明を組み立てる際は、まず2による整除、次に3による整除、最後に6による整除という三つの段階に分けられないか考えましょう。第9問で見たように、二つの整除性だけから積による整除性を無条件に結論づけることはできません。最後の段階も根拠を示す必要があります。
"

/-- 任意の整数 `n` について、`n ^ 3 - n` が6の倍数であることを示してください。 -/
Statement six_dvd_cube_sub_self (n : ℤ) : (6 : ℤ) ∣ n ^ 3 - n := by
  Hint (hidden := true) "差を連続する三つの整数の積に分解できます。そのうち二つをまとめると、第1問で調べた平方と元の数の和が現れます。まず積が2の倍数になる理由を考えましょう。"
  have htwo : (2 : ℤ) ∣ n ^ 3 - n := by
    rcases square_add_self_even n with ⟨k, hk⟩
    refine ⟨k * (n - 1), ?_⟩
    calc
      n ^ 3 - n = (n ^ 2 + n) * (n - 1) := by ring
      _ = (2 * k) * (n - 1) := by rw [hk]
      _ = 2 * (k * (n - 1)) := by ring
  Hint (hidden := true) "続いて積が3の倍数であることを示しましょう。元の数を3で割った余りが0、1、2の場合に、連続する三つの整数のうちどれが3の倍数になるでしょうか。"
  have hthree : (3 : ℤ) ∣ n ^ 3 - n := by
    have hcases : ∃ k : ℤ, n = 3 * k ∨ n = 3 * k + 1 ∨ n = 3 * k + 2 := by
      use n / 3
      omega
    rcases hcases with ⟨k, h0 | h1 | h2⟩
    · refine ⟨k * (n ^ 2 - 1), ?_⟩
      rw [h0]
      ring
    · refine ⟨k * n * (n + 1), ?_⟩
      rw [h1]
      ring
    · refine ⟨(k + 1) * n * (n - 1), ?_⟩
      rw [h2]
      ring
  Hint (hidden := true) "3の倍数だという証明から、3を掛ける整数を取り出します。その整数が偶数か奇数かで分け、奇数の場合は元の積が偶数だという事実と両立するか確かめましょう。"
  rcases hthree with ⟨q, hq⟩
  rcases Int.even_or_odd' q with ⟨r, heven | hodd⟩
  · exact ⟨r, by rw [hq, heven]; ring⟩
  · exfalso
    rcases htwo with ⟨s, hs⟩
    rw [hq, hodd] at hs
    omega

Conclusion "式を因数分解して既習の結果と余りによる場合分けを使い、2の倍数であり3の倍数でもあることを示しました。

最後に n³−n=3q と書くと、左辺は偶数です。q が奇数なら3q も奇数となって矛盾するため、q=2r となる整数 r が存在します。したがって n³−n=6r であり、r が n³−n の6による整除を示す証人です。2と3が互いに素であることを使う別解もあります。
"
