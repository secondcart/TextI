import Game.Metadata

def MultipleOf (m n : ℤ) : Prop :=
  ∃ k : ℤ, n = m * k

/-- `MultipleOf m n` は、`n` が `m` の倍数だという命題です。`n = m * k` を満たす整数 `k` が存在することを表します。 -/
DefinitionDoc MultipleOf as "倍数の定義"
