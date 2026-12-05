import Game.Doc.Counterexamples

World "Counterexamples"
Level 2
Title "反例を存在命題として示す"

Introduction "
### 反例の二つの条件を示す
前の問題と同じ主張を、今回は反例を指定する形で否定します。全称命題と含意の否定を内側に移すと、数学的には `∃ p : ℕ, Nat.Prime p ∧ ¬ Odd p` という命題になります。自然数が奇数でないことと偶数であることは同値なので、Lean の `push Not` はさらに `¬ Odd p` を `Even p` に書き換えます。実際のゴールは `∃ p : ℕ, Nat.Prime p ∧ Even p` です。

この形なら、`use` で候補を選び、`constructor` で「素数である」と「偶数である」の二つの条件を順に示せます。自然数について `Even p` は `p = k + k` を満たす自然数 `k` が存在するという命題です。整数について学んだ `IsEven` と同じ偶数性を表しますが、今回は Mathlib の `Even` を使います。
"

/-- 素数であって奇数でない数を選び、すべての素数が奇数だという主張を否定してください。 -/
Statement :
    ¬ (∀ p : ℕ, Nat.Prime p → Odd p) := by
  Hint "`push Not` で、素数であり、かつ偶数である自然数が存在することを示すゴールに書き換えましょう。"
  push Not
  Hint "前の問題で使った `2` を `use 2` で選びましょう。"
  use 2
  Hint "`constructor` で、選んだ数が素数であることと、偶数であることを示す二つのゴールに分けましょう。"
  constructor
  Hint "`exact Nat.prime_two` で、2が素数であることを示しましょう。"
  exact Nat.prime_two
  Hint "残りは `Even (2 : ℕ)` です。`2 = 1 + 1` なので、偶数であることを示す証人として `use 1` を入力しましょう。"
  use 1

Conclusion "素数でありながら偶数である2を反例として示しました。前の問題では全称命題が成り立つと仮定して矛盾を導きましたが、今回は反例の存在を直接示しました。どちらも同じ主張を否定する証明です。最後の `use 1` では、偶数であることの証人を明示しています。"
