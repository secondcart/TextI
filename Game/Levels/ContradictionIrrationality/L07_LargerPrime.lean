import Game.Doc.ContradictionIrrationality
import Mathlib.Data.Nat.Factorial.Basic

/-- `n.factorial` は `1` から `n` までの自然数の積です。`0.factorial = 1` です。 -/
DefinitionDoc Nat.factorial as "自然数の階乗"

/-- `n.minFac` は `n ≥ 2` のとき、`n` を割るもっとも小さい素数です。 -/
DefinitionDoc Nat.minFac as "最小の素因数"

/-- `Nat.factorial_pos n` は、`n.factorial > 0` を示します。 -/
TheoremDoc Nat.factorial_pos as "階乗は正"

/-- `Nat.dvd_factorial hm hmn` は、`0 < m` と `m ≤ n` から `m ∣ n.factorial` を示します。 -/
TheoremDoc Nat.dvd_factorial as "1からnまでの自然数はnの階乗を割る"

/-- `Nat.minFac_prime h` は `h : n ≠ 1` から、最小の素因数 `n.minFac` が素数であると示します。 -/
TheoremDoc Nat.minFac_prime as "最小の素因数は素数"

/-- `Nat.minFac_dvd n` は `n.minFac ∣ n` を示します。 -/
TheoremDoc Nat.minFac_dvd as "最小の素因数は元の数を割る"

/-- `Nat.Prime.pos hp` は素数が正であることを示します。 -/
TheoremDoc Nat.Prime.pos as "素数は正"

/-- `Nat.Prime.one_lt hp` は素数が1より大きいことを示します。 -/
TheoremDoc Nat.Prime.one_lt as "素数は1より大きい"

/-- `Nat.dvd_add_right h` は `h : a ∣ b` のもとで `a ∣ b + c ↔ a ∣ c` を示します。 -/
TheoremDoc Nat.dvd_add_right as "共通の倍数を足し引きして整除を調べる"

/-- `Nat.dvd_one` は自然数について `p ∣ 1 ↔ p = 1` を示します。 -/
TheoremDoc Nat.dvd_one as "1を割り切る自然数は1"

/-- `refine ⟨値, 証明, ?_⟩` のように、分かっている部分を渡して `?_` の部分を新しいゴールに残せます。 -/
TacticDoc refine

World "ContradictionIrrationality"
Level 11
Title "ユークリッドの方法で大きい素数を見つける"

Introduction "
### 階乗に1を足した数に注目する
`Nat.Prime p` は、自然数 `p` が素数であるという命題です。素数は2以上の自然数で、正の約数が1と自分自身だけです。ここでは、どの自然数 `N` に対しても `N` より大きい素数があることを示します。

`N.factorial` は `1` から `N` までの自然数をすべて掛けた数です。`N = 0` では `0.factorial = 1` とします。`N.factorial + 1` は2以上なので素因数を持ちます。その最小の素因数を `p` とすると、定義から `p` は `N.factorial + 1` を割ります。`p` が `N` 以下なら階乗も割りますが、このとき階乗と `N.factorial + 1` の差について何がいえるでしょうか。
"

/-- どの自然数 `N` に対しても、`N` より大きい素数があることを示してください。 -/
Statement : ∀ N : ℕ, ∃ p : ℕ, Nat.Prime p ∧ N < p := by
  Hint "`intro N` で任意の自然数を受け取りましょう。"
  intro N
  Hint (hidden := true) "`Nat.factorial_pos` から階乗が正だと分かります。そこに1を足した数は1ではないことを示し、`Nat.minFac_prime` で最小の素因数が素数だと確かめましょう。"
  have hpos : 0 < N.factorial := Nat.factorial_pos N
  have hM : N.factorial + 1 ≠ 1 := by omega
  have hp : Nat.Prime (N.factorial + 1).minFac := Nat.minFac_prime hM
  Hint (hidden := true) "最小の素因数と `{hp}` を先に渡し、`N` より大きいことだけを `?_` に残します。`refine ⟨({N}.factorial + 1).minFac, {hp}, ?_⟩` と書けます。"
  refine ⟨(N.factorial + 1).minFac, hp, ?_⟩
  Hint (hidden := true) "背理法で、この素因数が `{N}` 以下だと仮定しましょう。そのとき `Nat.dvd_factorial` により `{N}.factorial` も割り切れます。"
  by_contra h
  have hle : (N.factorial + 1).minFac ≤ N := by omega
  have h1 : (N.factorial + 1).minFac ∣ N.factorial := Nat.dvd_factorial (Nat.Prime.pos hp) hle
  have h2 : (N.factorial + 1).minFac ∣ N.factorial + 1 := Nat.minFac_dvd _
  Hint (hidden := true) "`Nat.dvd_add_right` と `{h1}`、`{h2}` を使って、差の1も割り切れると示せます。1を割る自然数は1ですが、素数は1より大きいことと矛盾します。"
  have h3 : (N.factorial + 1).minFac ∣ 1 := (Nat.dvd_add_right h1).mp h2
  have hone : (N.factorial + 1).minFac = 1 := Nat.dvd_one.mp h3
  have hlt : 1 < (N.factorial + 1).minFac := Nat.Prime.one_lt hp
  omega

NewTactic refine
NewTheorem Nat.factorial_pos Nat.dvd_factorial Nat.minFac_prime Nat.minFac_dvd
NewTheorem Nat.Prime.pos Nat.Prime.one_lt Nat.dvd_add_right Nat.dvd_one
NewDefinition Nat.factorial Nat.minFac

Conclusion "
### 紙の証明
> `N! + 1` の最小の素因数を `p` とする。もし `p ≤ N` なら、`p` は `1, …, N` の一つなので `N!` を割る。また、選び方から `p` は `N! + 1` を割る。したがって差の1も割ることになり、素数であることと矛盾する。よって `N < p` を満たす素数がある。

有限個の素数に上限を置いても、その上限を超える素数が得られます。
"
