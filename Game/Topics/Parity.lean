import Game.Topics.Even

def IsOdd (n : ℤ) : Prop :=
  ∃ k : ℤ, n = 2 * k + 1

/-- `IsOdd n` は、整数 `n` を `2 * k + 1` と書ける整数 `k` が存在するという命題です。 -/
DefinitionDoc IsOdd as "奇数の定義"
