import Game.Doc.Quantifiers
import Game.Mathlib.ParityInequalitiesSets
import Game.Topics.Parity

/-- `nlinarith` は、2乗や変数どうしの積を含む等式・不等式を扱うタクティクです。`nlinarith only [h]` と書くと、仮定のうち `h` を指定してゴールを示します。 -/
TacticDoc nlinarith

/-- どの整数 `n` についても、`n = 2 * k` または `n = 2 * k + 1` を満たす整数 `k` が存在します。`Int.even_or_odd' n` から、整数 `k` と二通りの等式を取り出せます。 -/
TheoremDoc Int.even_or_odd' as "整数は偶数または奇数"
