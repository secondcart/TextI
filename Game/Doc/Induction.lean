import Game.Doc.EquivalenceSets
import Game.Mathlib.Induction

/-- 自然数 `n` について `induction n` を使うと、主張を `n = 0` の場合と帰納段階に分けます。帰納段階では、主張が `k` で成り立つという仮定のもとで、`k + 1` でも成り立つと示します。 -/
TacticDoc induction

/-- `rename_i k ih` は、Lean が自動で付けた参照できない名前を `k` や `ih` に変えます。帰納段階で自然数と帰納法の仮定に名前を付けるときに使えます。 -/
TacticDoc rename_i

/-- `simp` は、登録されている定理で式や命題を簡約します。例えば、自然数の `n + 0` を `n` にできます。 -/
TacticDoc simp

/-- `simpa using h` は、証明 `h` の型とゴールを簡約して、同じ形になれば `h` を使って証明を終えます。`simpa only [定理] using h` は、指定した定理で簡約します。 -/
TacticDoc simpa

/-- `symm` は、等式のゴールの左辺と右辺を入れ替えます。 -/
TacticDoc symm

/-- `Nat.succ k` は、自然数 `k` の一つ次の数です。`k + 1` と同じ値を表します。 -/
DefinitionDoc Nat.succ as "自然数の一つ次の数"

/-- `Finset.range n` は、0以上 `n` 未満の自然数の有限集合です。例えば `Finset.range 3` は `0`、`1`、`2` を含みます。 -/
DefinitionDoc Finset.range as "0から始まる有限集合"

/-- `congrArg f h` は、等式 `h : a = b` の両辺に関数 `f` を適用して、`f a = f b` を示します。 -/
TheoremDoc congrArg as "等式の両辺に同じ関数を適用する"

/-- `Nat.add_succ` は `a + Nat.succ b = Nat.succ (a + b)` を示します。 -/
TheoremDoc Nat.add_succ as "足す数を1増やすと和も1増える"

/-- `Finset.sum_range_succ` は、`0` から `n` までの有限和を、`0` 以上 `n` 未満の範囲の和と最後の項 `f n` に分けます。 -/
TheoremDoc Finset.sum_range_succ as "有限和の最後の項を分ける"

/-- `Nat.div_eq_of_eq_mul_right` は、自然数 `d` が正で `m = d * k` なら、`m / d = k` を示します。 -/
TheoremDoc Nat.div_eq_of_eq_mul_right as "自然数の除算を乗算の等式から示す"

/-- `mul_add` は、`a * (b + c) = a * b + a * c` を示す分配法則です。 -/
TheoremDoc mul_add as "掛け算を足し算に分配する"

/-- `pow_succ` は、`a ^ (n + 1) = a ^ n * a` を示します。 -/
TheoremDoc pow_succ as "累乗を一段展開する"

/-- `induction n using Nat.strong_induction_on` では、ある `k` の主張を示すとき、`k` より小さいすべての自然数で主張が成り立つと仮定できます。 -/
TheoremDoc Nat.strong_induction_on as "強い数学的帰納法"

/-- `induction n, hn using Nat.le_induction` は、下限の仮定 `hn : m ≤ n` があるとき、`n = m` を基底にして帰納法を使います。 -/
TheoremDoc Nat.le_induction as "指定した自然数から帰納法を始める"

/-- `Nat.mul_le_mul_left k h` は、自然数の不等式 `h : a ≤ b` の両辺に `k` を掛け、`k * a ≤ k * b` を示します。 -/
TheoremDoc Nat.mul_le_mul_left as "自然数の不等式の両辺に同じ数を掛ける"
