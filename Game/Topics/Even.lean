import Game.Metadata

def IsEven (n : ℤ) : Prop :=
  ∃ k : ℤ, n = 2 * k

/-- `IsEven n` は、整数 `n` を `2 * k` と書ける整数 `k` が存在するという命題です。 -/
DefinitionDoc IsEven as "偶数の定義"
