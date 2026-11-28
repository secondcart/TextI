import Game.Doc.Induction

/-- `Nat.prime_two` は、自然数 `2` が素数であることを示す定理です。 -/
TheoremDoc Nat.prime_two as "2は素数である"

/-- `decide` は、Lean が計算で真偽を判定できる命題を、その判定結果が真の場合に証明します。具体的な自然数の割り切りや素数性などを確かめるときに使えます。 -/
TacticDoc decide

/-- 自然数について `Odd n` は、`n = 2 * k + 1` を満たす自然数 `k` が存在するという命題です。 -/
DefinitionDoc Odd as "奇数であること"

/-- `continuous_id` は、どの入力もそのまま返す恒等関数が連続であることを示します。実数では `Continuous (fun x : ℝ => x)` の証明として使えます。 -/
TheoremDoc continuous_id as "恒等関数は連続"
