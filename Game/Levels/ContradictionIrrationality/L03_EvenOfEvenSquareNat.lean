import Game.Doc.ContradictionIrrationality
import Game.Levels.ContradictionIrrationality.L11_IsEvenIffDvd
import Game.Levels.ContrapositionParity.L05_EvenOfEvenSquare

/-- `Nat.Prime n` は、自然数 `n` が素数であることを表します。素数は2以上で、正の約数が1と自身だけです。 -/
DefinitionDoc Nat.Prime as "素数の定義"

/-- 自然数の2乗が2で割り切れるなら、もとの自然数も2で割り切れます。 -/
TheoremDoc even_of_even_square_nat as "2乗が偶数ならもとの自然数も偶数"

World "ContradictionIrrationality"
Level 6
Title "2乗が偶数ならもとの自然数も偶数"

Introduction "
### 割り切れることを表す
自然数を `1, 2, 3, …` とする流儀もあります。Lean の `ℕ` は `0, 1, 2, …` からなる型です。`(n : ℤ)` と書くと、自然数 `n` を同じ値の整数として扱えます。

`a ∣ b` は「`b` は `a` で割り切れる」と読みます。自然数の場合、ある自然数 `k` について `b = a * k` と書けるという意味です。たとえば `6 = 2 * 3` なので `2 ∣ 6` が成り立ちます。`2 ∣ n` は自然数 `n` が偶数であることを表します。

証明欄で `\\dvd` と入力して Tab キーを押すと、`∣` が入ります。

### 整数で証明した偶数の性質を使う
第5回で、整数の2乗が偶数なら、元の整数も偶数だと証明しました。今回は、自然数についての仮定をいったん整数の条件に移して、この定理を使います。最後に自然数の整除に戻します。
"

/-- `2 ∣ n ^ 2` から `2 ∣ n` を示してください。 -/
Statement even_of_even_square_nat (n : ℕ)
    (h : 2 ∣ n ^ 2) : 2 ∣ n := by
  Hint "`exact_mod_cast` で、自然数の整除を整数の整除に移します。`have hZ : (2 : ℤ) ∣ ({n} : ℤ) ^ 2 := by exact_mod_cast {h}` と書きましょう。"
  have hZ : (2 : ℤ) ∣ (n : ℤ) ^ 2 := by exact_mod_cast h
  Hint "`isEven_iff_two_dvd` の `.mpr` を使うと、2で割り切れることから `IsEven` が従います。`have hsq : IsEven (({n} : ℤ) ^ 2) := (isEven_iff_two_dvd _).mpr {hZ}` と書きましょう。`_` に入る整数はゴールの型から Lean が補います。"
  have hsq : IsEven ((n : ℤ) ^ 2) := (isEven_iff_two_dvd _).mpr hZ
  Hint "整数の2乗について第5回で証明した `even_of_even_square_custom` を使います。`have hn : IsEven ({n} : ℤ) := even_of_even_square_custom _ {hsq}` と書きましょう。"
  have hn : IsEven (n : ℤ) := even_of_even_square_custom _ hsq
  Hint "今度は同値の `.mp` を使って整除の証明を得ます。`have hd : (2 : ℤ) ∣ ({n} : ℤ) := (isEven_iff_two_dvd _).mp {hn}` と書きましょう。"
  have hd : (2 : ℤ) ∣ (n : ℤ) := (isEven_iff_two_dvd _).mp hn
  Hint "`exact_mod_cast {hd}` で自然数の整除に戻しましょう。"
  exact_mod_cast hd

NewTactic exact_mod_cast
NewDefinition Nat.Prime

Conclusion "自然数で書かれた仮定を整数に移し、第5回で証明した偶数の性質を適用してから自然数に戻しました。"
