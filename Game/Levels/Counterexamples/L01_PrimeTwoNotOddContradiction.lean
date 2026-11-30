import Game.Doc.Counterexamples

-- Flat Proof: allow one-step auxiliary goals in both Statement and Runner.
set_option linter.oldObtain false

World "Counterexamples"
Level 1
Title "すべての素数が奇数だと仮定すると矛盾する"

Introduction "
### 全称命題の否定と反例
`∀ p : ℕ, Nat.Prime p → Odd p` は、どの自然数 `p` についても、`p` が素数なら奇数だという主張です。これを否定するには、素数であり、かつ奇数でない数を一つ示せば十分です。そのような数を**反例**と呼びます。

ここで `Odd p` は、自然数 `k` を使って `p = 2 * k + 1` と書けることです。
Leanでは、`2` が素数であることを表す定理 `Nat.prime_two` を使えます。この問題の Theorems にも登録してあります。今回は素数である `2` に注目します。すべての素数が奇数だと仮定すると `2` も奇数になるので、奇数の定義からどんな等式が得られるか確かめましょう。
"

/-- `2` を使い、すべての素数が奇数だという主張を否定してください。 -/
Statement :
    ¬ (∀ p : ℕ, Nat.Prime p → Odd p) := by
  Hint "`intro h` で、すべての素数が奇数だと仮定しましょう。ゴールは `False` になります。"
  intro h
  Hint "`obtain hodd : Odd (2 : ℕ)` として、2が奇数であるという結論を仮定から導きます。`apply h` で「2が素数であること」が新たなゴールになり、`exact Nat.prime_two` で示せます。"
  obtain hodd : Odd (2 : ℕ)
  apply h
  exact Nat.prime_two
  Hint "`rcases hodd with ⟨k, hk⟩` で、奇数の定義から自然数 `k` と等式 `hk` を取り出します。"
  rcases hodd with ⟨k, hk⟩
  Hint "`hk` は `2 = 2 * k + 1` です。自然数ではこの等式は成り立たないので、`omega` で矛盾を示しましょう。"
  omega

NewDefinition Odd
NewTheorem Nat.prime_two

Conclusion "2が素数であることを使って、素数がすべて奇数だという仮定から矛盾を導きました。"
