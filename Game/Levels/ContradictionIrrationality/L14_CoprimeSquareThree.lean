import Game.Levels.ContradictionIrrationality.L04_CoprimeSquareNe
import Game.Levels.ContradictionIrrationality.L13_ThreeDvdNat

/-- 互いに素な自然数 `p` と `q` は `p ^ 2 = 3 * q ^ 2` を満たしません。 -/
TheoremDoc coprime_square_three_ne as "互いに素な分子と分母の平方は3倍の関係にならない"

World "ContradictionIrrationality"
Level 13
Title "3倍の等式は互いに素な条件と矛盾する"

Introduction "
### 分子と分母の共通の約数を探す
`p ^ 2 = 3 * q ^ 2` を仮定すると、`p ^ 2` は3の倍数です。前の問題で証明した定理を使い、`p` を3の倍数として書けます。続けて、もとの等式から `q` について何が分かるか考えましょう。

第7問では、2を使って同じ形の矛盾を導きました。今回は3を共通の約数として取り出します。
"

/-- `p` と `q` が互いに素なら、`p ^ 2 ≠ 3 * q ^ 2` が成り立つことを示してください。 -/
Statement coprime_square_three_ne (p q : ℕ) (hcop : Nat.Coprime p q) :
    p ^ 2 ≠ 3 * q ^ 2 := by
  Hint (hidden := true) "等式を仮定し、平方の整除から元の数の整除を導く前の問題の結果を使いましょう。"
  intro hsq
  have hp : 3 ∣ p := three_dvd_nat p ⟨q ^ 2, hsq⟩
  obtain ⟨k, rfl⟩ := hp
  Hint (hidden := true) "`(3 * {k}) ^ 2 = 9 * {k} ^ 2` と展開すると、もとの等式を整理して `{q} ^ 2` が3の倍数だと分かります。第7問で使った、平方から元の数へ進む手順を繰り返しましょう。"
  have hscaled : (3 * k) ^ 2 = 9 * k ^ 2 := by ring
  have hqeq : q ^ 2 = 3 * k ^ 2 := by linarith only [hscaled, hsq]
  have hq : 3 ∣ q := three_dvd_nat q ⟨k ^ 2, hqeq⟩
  Hint (hidden := true) "`3` は両方を割るので最大公約数も割ります。最大公約数が1であるという仮定を使いましょう。"
  have hgcd : 3 ∣ Nat.gcd (3 * k) q := Nat.dvd_gcd ⟨k, rfl⟩ hq
  rw [hcop] at hgcd
  norm_num at hgcd

Conclusion "平方の余りを調べた結果から、分子と分母がともに3の倍数になると分かりました。これは、互いに素であることに矛盾します。"
