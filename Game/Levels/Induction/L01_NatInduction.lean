import Game.Doc.Induction

set_option tactic.hygienic true

World "Induction"
Level 12
Title "発展　帰納法で 0 + n = n を示す"

Introduction "
自然数の足し算は後ろの数について順に定義できます。左の数を `a` とすると、`a + 0` は `a` で、`a + (k + 1)` は `a + k` の次の数です。

この問題では、左に0を足した場合の等式を右側の数について帰納法で確かめます。見慣れた等式でも、定義からどのようにつながるか見てみましょう。
"

/-- どの自然数 `n` についても `0 + n = n` と示してください。 -/
Statement (n : ℕ) : 0 + n = n := by
  Hint (hidden := true) "右側の自然数について帰納法を使いましょう。基底での等式は、0を足す定義だけで確かめられます。"
  induction n
  · rfl
  · rename_i k ih
    Hint (hidden := true) "次の数での等式は、帰納法の仮定から自然数の計算で従います。"
    omega

NewTactic simpa
NewTheorem Nat.add_succ congrArg

Conclusion "
0の場合を示し、`k` の場合から `k + 1` の場合を導いたので、すべての自然数について証明できました。

帰納段階を足し算の定義からたどる書き方もあります。 `congrArg Nat.succ ih` で仮定の両辺を次の数にし、`simpa only [Nat.add_succ] using congrArg Nat.succ ih` でゴールとの形の違いをそろえます。
"
