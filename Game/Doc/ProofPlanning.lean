import Game.Doc.ReadableProofs

/-- `dvd_trans hab hbc` は、`hab : a ∣ b` と `hbc : b ∣ c` から、`a ∣ c` を示します。 -/
TheoremDoc dvd_trans as "整除関係の推移性"

/-- `le_of_lt h` は、`h : a < b` から `a ≤ b` を示します。例えば、正であるという仮定から非負であることを導けます。 -/
TheoremDoc le_of_lt as "厳密な不等式から等号を含む不等式を示す"

/-- 実数では、`sub_eq_zero` は `b - c = 0 ↔ b = c` を表します。`.mp` で差が0であることから等号を、`.mpr` で等号から差が0であることを示します。 -/
TheoremDoc sub_eq_zero as "差が0であることと等しいことの同値"

/-- `False.elim h` は、矛盾の証明 `h : False` から、現在のゴールを示します。矛盾が生じる場合を閉じるときに使えます。例えば `ha : a ≠ 0` は `a = 0 → False` なので、`hzero : a = 0` があれば `ha hzero : False` が得られます。その証明を `False.elim` に渡します。 -/
DefinitionDoc False.elim as "矛盾からゴールを示す"
