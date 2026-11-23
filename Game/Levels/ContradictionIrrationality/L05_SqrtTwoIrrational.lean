import Game.Levels.ContradictionIrrationality.L04_CoprimeSquareNe
import Game.Levels.ContradictionIrrationality.L12_SqrtFractionSquare

/-- `Irrational x` は、実数 `x` が有理数として表せないという命題です。 -/
DefinitionDoc Irrational as "無理数であること"

/-- `exists_rat_of_not_irrational h` は、無理数でない実数 `x` を表す有理数 `r` と、`x = (r : ℝ)` という等式を返します。 -/
TheoremDoc exists_rat_of_not_irrational as "無理数でなければ有理数で表せる"

/-- `Irrational.ne_rat hx r` は、無理数 `x` が有理数 `r` に等しくないことを示します。 -/
TheoremDoc Irrational.ne_rat as "無理数は有理数と等しくない"

/-- 非負の有理数は、互いに素な自然数の分子・分母を用いた分数で表せます。分母は0以外です。 -/
TheoremDoc nonnegative_rational_as_coprime_fraction as "非負の有理数を既約分数で表す"

theorem nonnegative_rational_as_coprime_fraction {x : ℝ} (hx : 0 ≤ x) (hr : ¬ Irrational x) :
    ∃ p q : ℕ, q ≠ 0 ∧ Nat.Coprime p q ∧ x = (p : ℝ) / (q : ℝ) := by
  rcases exists_rat_of_not_irrational hr with ⟨r, heq⟩
  have hrR : 0 ≤ (r : ℝ) := by
    rw [← heq]
    exact hx
  have hrQ : 0 ≤ r := by exact_mod_cast hrR
  have hn : (r.num.natAbs : ℤ) = r.num := Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hrQ)
  have hnR : (r.num.natAbs : ℝ) = (r.num : ℝ) := by rw [← Int.cast_natCast, hn]
  exact ⟨r.num.natAbs, r.den, r.den_ne_zero, r.reduced, by rw [heq, hnR, Rat.cast_def]⟩

/-- 互いに素な自然数 `p, q` に対し `p ^ 2 = d * q ^ 2` が不可能なら、`√d` は無理数です。 -/
TheoremDoc irrational_sqrt_of_coprime_square_ne as "既約分数の矛盾から平方根の無理数性を示す"

theorem irrational_sqrt_of_coprime_square_ne (d : ℕ)
    (h : ∀ p q : ℕ, Nat.Coprime p q → p ^ 2 ≠ d * q ^ 2) :
    Irrational (Real.sqrt (d : ℝ)) := by
  by_contra hr
  rcases nonnegative_rational_as_coprime_fraction (Real.sqrt_nonneg _) hr with ⟨p, q, hq, hcop, hx⟩
  exact h p q hcop (nat_square_of_sqrt_eq_div d p q hq hx)

/-- 2の平方根は無理数です。既約分数で表せると仮定し、分子と分母の偶奇から矛盾を導きます。 -/
TheoremDoc irrational_sqrt_two_custom as "2の平方根は無理数"

World "ContradictionIrrationality"
Level 9
Title "2の平方根は無理数"

Introduction "
### 既約分数で表せると仮定する
整数を分子と分母にした分数で表せる実数を**有理数**と呼びます。分母は0以外です。有理数として表せない実数が**無理数**です。Lean では `Irrational` で表します。

非負の有理数を約分すると、分子 `p` と分母 `q` を互いに素な自然数として選べます。この表し方を**既約分数**と呼びます。`√2` が有理数だと仮定し、第7問の分子・分母の偶奇の結論と、第8問の平方根から自然数の等式への変換を組み合わせましょう。
"

/-- `Real.sqrt 2` が無理数であることを示してください。 -/
Statement irrational_sqrt_two_custom : Irrational (Real.sqrt 2) := by
  Hint "`by_contra h` で、`√2` が無理数でないと仮定しましょう。"
  by_contra h
  Hint "`Real.sqrt_nonneg 2` は、2の平方根が0以上だという証明です。`nonnegative_rational_as_coprime_fraction` にこれと `{h}` を渡し、分子 `p`、分母 `q`、分母が0でないこと `hq`、互いに素であること `hcop`、分数の等式 `heq` を取り出しましょう。入力は `rcases nonnegative_rational_as_coprime_fraction (Real.sqrt_nonneg 2) {h} with ⟨p, q, hq, hcop, heq⟩` です。"
  rcases nonnegative_rational_as_coprime_fraction (Real.sqrt_nonneg 2) h with ⟨p, q, hq, hcop, heq⟩
  Hint "第8問の `nat_square_of_sqrt_eq_div` で、自然数の等式を得ます。`have hsq : {p} ^ 2 = 2 * {q} ^ 2 := nat_square_of_sqrt_eq_div 2 {p} {q} {hq} {heq}` と入力しましょう。"
  have hsq : p ^ 2 = 2 * q ^ 2 := nat_square_of_sqrt_eq_div 2 p q hq heq
  Hint "`coprime_square_ne` は、互いに素な分子・分母ではこの等式があり得ないことを示しました。`exact coprime_square_ne {p} {q} {hcop} {hsq}` で矛盾を示しましょう。"
  exact coprime_square_ne p q hcop hsq

NewTheorem nonnegative_rational_as_coprime_fraction exists_rat_of_not_irrational Irrational.ne_rat
NewDefinition Irrational

Conclusion "
### 紙の証明
> `√2` が有理数だと仮定する。`√2 ≥ 0` なので、`√2 = p/q` を満たす互いに素な自然数 `p, q` があり、`q ≠ 0` である。両辺を2乗して分母を払うと `p² = 2q²` となる。第7問により、この等式を満たす `p, q` の両方は偶数となるため、互いに素であることに矛盾する。よって `√2` は無理数である。

分数で表す段階、自然数の等式を得る段階、偶奇から矛盾を示す段階を分けて証明しました。
"
