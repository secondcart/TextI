import Game.Levels.ContradictionIrrationality
import Game.Doc.ProofPlanning

World "ComprehensiveReview"
Level 12
Title "平方根6の無理数性を既習の定理から示す"

Introduction "√6 が無理数であることを証明します。2や3の平方根で用いた既約分数の議論を思い出し、今回の6という係数に合う推論を考えましょう。"

/-- 6の平方根が無理数であることを示してください。 -/
Statement : Irrational (Real.sqrt 6) := by
  Hint (hidden := true) "第6回で平方根の無理数性を示すために使った一般の補助定理を探しましょう。"
  apply irrational_sqrt_of_coprime_square_ne 6
  intro p q hcop hsq
  Hint (hidden := true) (strict := true) "6は2の倍数なので、`have hp2 : 2 ∣ {p} ^ 2 := by refine ⟨3 * {q} ^ 2, ?_⟩; rw [{hsq}]; ring` と書けます。"
  have hp2 : 2 ∣ p ^ 2 := by refine ⟨3 * q ^ 2, ?_⟩; rw [hsq]; ring
  Hint (hidden := true) (strict := true) "平方の偶数性から `have hp : 2 ∣ {p} := by apply even_of_even_square_nat; exact {hp2}` を示します。"
  have hp : 2 ∣ p := by apply even_of_even_square_nat; exact hp2
  rcases hp with ⟨k, hk⟩
  rw [hk] at hsq
  Hint (hidden := true) (strict := true) "両辺の共通因子2を整理して `have he : 2 * {k} ^ 2 = 3 * {q} ^ 2 := by nlinarith only [{hsq}]` を示しましょう。"
  have he : 2 * k ^ 2 = 3 * q ^ 2 := by nlinarith only [hsq]
  Hint (hidden := true) (strict := true) "3は奇数なので、3q² が偶数なら q² は偶数です。`have hr : {q} ^ 2 % 2 = 0 := by omega` で確かめましょう。"
  have hr : q ^ 2 % 2 = 0 := by omega
  Hint (hidden := true) (strict := true) "`have hq2 : 2 ∣ {q} ^ 2 := by apply Nat.dvd_of_mod_eq_zero; exact {hr}` と書けます。"
  have hq2 : 2 ∣ q ^ 2 := by apply Nat.dvd_of_mod_eq_zero; exact hr
  Hint (hidden := true) (strict := true) "`have hq : 2 ∣ {q} := by apply even_of_even_square_nat; exact {hq2}` を示しましょう。"
  have hq : 2 ∣ q := by apply even_of_even_square_nat; exact hq2
  Hint (hidden := true) (strict := true) "共通の約数2を最大公約数に移します。`have hgcd : 2 ∣ Nat.gcd {p} {q} := by apply Nat.dvd_gcd; exact ⟨{k}, {hk}⟩; exact {hq}` と書けます。"
  have hgcd : 2 ∣ Nat.gcd p q := by apply Nat.dvd_gcd; exact ⟨k, hk⟩; exact hq
  rw [hcop] at hgcd
  norm_num at hgcd

Conclusion "6は合成数なので、平方が6の倍数であることから直接6の倍数を示す方針ではなく、2に着目しました。p=2k を代入すると 2k²=3q² となり、3が奇数であることから q² も偶数です。p と q がともに偶数となり、互いに素という仮定と矛盾します。第6回の結果を新しい係数に合わせて組み合わせました。"
