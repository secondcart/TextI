import Game.Topics.Parity

World "even"
Level 4
Title "奇数を二通りの式で表す"

Introduction "
奇数 `IsOdd n` の定義は、`n = 2 * k + 1` を満たす整数 `k` があるという意味です。`n = 2 * k - 1` と書けることも同じ条件になると示します。例えば、5は `2 * 2 + 1` とも `2 * 3 - 1` とも書けます。同じ文字 `k` を使っていても、二つの式で選ぶ整数は別々です。

`↔` は、左右の条件が互いにもう一方を導くという意味です。`constructor` で二つの向きに分け、各向きで `intro h` と書くと仮定に `h` という名前が付きます。
"

/-- `n` が奇数であることと、`n = 2 * k - 1` を満たす整数 `k` が存在することが同値だと示してください。 -/
Statement (n : ℤ) : IsOdd n ↔ ∃ k : ℤ, n = 2 * k - 1 := by
  Hint "`constructor` で左右の含意に分けましょう。"
  constructor
  · Hint "`intro h` と書き、左の条件を仮定として受け取ります。"
    intro h
    Hint "`rcases {h} with ⟨k, hk⟩` で奇数の定義にある整数と等式を得られます。"
    rcases h with ⟨k, hk⟩
    Hint "`2 * {k} + 1` と `2 * ({k} + 1) - 1` は同じです。`use {k} + 1` で整数を選び、`rw [{hk}]` と `ring` で等式を確かめましょう。"
    use k + 1
    rw [hk]
    ring
  · Hint "逆向きでは `intro h` に続けて `rcases h with ⟨k, hk⟩` と書き、`n = 2 * k - 1` と表せる整数を受け取ります。"
    intro h
    rcases h with ⟨k, hk⟩
    Hint "`unfold IsOdd` でゴールを奇数の定義に戻しましょう。今度は `2 * {k} - 1` を、どの整数を2倍して1を足した形にできますか。"
    unfold IsOdd
    use k - 1
    rw [hk]
    ring

NewTactic constructor intro
NewDefinition IsOdd

Conclusion "1を足す式と1を引く式は、2倍する整数を1ずらせば同じ値になります。どちらの向きでも、新しい整数が必要な等式を満たすと確かめました。"
