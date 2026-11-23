import Game.Doc.ContrapositionParity
import Game.Mathlib.ContradictionIrrationality

/-- `classical` は、証明の中で命題の真偽を古典論理で場合分けできるようにします。`by_contra h` はタクティク自身が背理法を適用するので、単独で使えます。 -/
TacticDoc classical

/-- `obtain ⟨k, hk⟩ := h` は、存在を表す証明 `h` から、条件を満たす値 `k` とその性質 `hk` を取り出します。 -/
TacticDoc obtain

/-- `rfl` は、左右が同じ式になる等式を示します。`obtain ⟨k, rfl⟩ := h` のように分解するときに書くと、得られた等式で変数を置き換えます。 -/
TacticDoc rfl

/-- 自然数 `d` が `p` と `q` の両方を割り切るなら、`d` はその最大公約数 `Nat.gcd p q` も割り切ります。 -/
TheoremDoc Nat.dvd_gcd as "公約数は最大公約数を割り切る"

/-- `exact_mod_cast h` は、数が自然数・整数・実数などの別の型に移されていても、等号や不等号、整除の関係を保てるときに、`h` を使ってゴールを示します。 -/
TacticDoc exact_mod_cast

/-- `Nat.prime_three` は、自然数 `3` が素数であることを示します。 -/
TheoremDoc Nat.prime_three as "3は素数"
