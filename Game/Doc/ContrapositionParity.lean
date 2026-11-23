import Game.Doc.ParityInequalitiesSets
import Game.Mathlib.ContrapositionParity

/-- ゴールが `P` のとき、`by_contra h` は `h : ¬ P` を仮定し、矛盾を表す `False` を示すゴールに切り替えます。 -/
TacticDoc by_contra

/-- `omega` は整数や自然数の足し算や定数倍を含む等式・不等式を扱います。`2 * k + 1 = 2 * m` のように、整数では成り立たない等式から矛盾を示すこともできます。 -/
TacticDoc omega

/-- ゴールが `P → Q` のとき、`contrapose` は対偶 `¬ Q → ¬ P` を示すゴールに切り替えます。 -/
TacticDoc contrapose

/-- `contrapose!` は対偶を取り、否定を式の内側に移します。`+distrib` を付けると、たとえば `¬ (P ∧ Q)` を `¬ P ∨ ¬ Q` の形にできます。 -/
TacticDoc «contrapose!» insert "contrapose! +distrib"

/-- `pow_two` は、2乗 `n ^ 2` を掛け算 `n * n` で表す等式です。 -/
TheoremDoc pow_two as "2乗は同じ数どうしの積"

/-- `mul_comm a b` は、整数などの掛け算で `a * b = b * a` が成り立つことを表します。 -/
TheoremDoc mul_comm as "掛け算の順序を入れ替える"
