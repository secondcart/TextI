import Game.Doc.Counterexamples

World "Counterexamples"
Level 2
Title "反例を存在命題として示す"

Introduction "
### 反例の二つの条件を示す
前の問題と同じ主張を、今回は反例を指定する形で否定します。`push Not` で全称命題と含意の否定を内側に移すと、`∃ p : ℕ, Nat.Prime p ∧ ¬ Odd p` になります。

この形なら、`use` で候補を選び、`constructor` で「素数である」と「奇数でない」の二つの条件を順に示せます。
"

/-- 素数であって奇数でない数を選び、すべての素数が奇数だという主張を否定してください。 -/
Statement :
    ¬ (∀ p : ℕ, Nat.Prime p → Odd p) := by
  Hint "`push Not` で、反例が存在することを示すゴールに書き換えましょう。"
  push Not
  Hint "前の問題で使った `2` を `use 2` で選びましょう。"
  use 2
  Hint "`constructor` で、選んだ数が素数であることと、奇数でないことを示す二つのゴールに分けましょう。"
  constructor
  · Hint "`exact Nat.prime_two` で、2が素数であることを示しましょう。"
    exact Nat.prime_two
  · Hint "残りは `¬ Odd (2 : ℕ)` です。`norm_num` は具体的な数の計算を使って命題を確認するタクティクです。2が奇数ではないことを確かめましょう。"
    norm_num

Conclusion "素数でありながら奇数でない2を示し、一つの反例で全称命題を否定しました。"
