import Game.Doc.Induction

open scoped BigOperators

set_option tactic.hygienic true

World "Induction"
Level 12
Title "平方数の和"

Introduction "
### 平方数を順に足す
`Finset.range (n + 1)` には0から `n` までが入ります。左辺ではその一つひとつを2乗して足すので、たとえば `n = 3` なら `0 ^ 2 + 1 ^ 2 + 2 ^ 2 + 3 ^ 2` です。

右辺には自然数の割り算が含まれています。第7問の自然数の和の公式と同じく、`symm` で左右を入れ替え、`Nat.div_eq_of_eq_mul_right` を `apply` します。最初に `0 < 6` を示し、その後は**和の6倍と分子が等しい**ことを帰納法で証明します。
"

/-- `0` から `n` までの平方数の和について、右辺の公式を証明してください。 -/
Statement (n : ℕ) :
    (∑ i ∈ Finset.range (n + 1), i ^ 2) = n * (n + 1) * (2 * n + 1) / 6 := by
  Hint (hidden := true) "第7問のように `symm` で左右を交換し、`Nat.div_eq_of_eq_mul_right` で割り算を掛け算の等式に帰着しましょう。"
  symm
  apply Nat.div_eq_of_eq_mul_right
  · Hint (hidden := true) "分母が正であること、すなわち `0 < 6` を `norm_num` で示します。"
    norm_num
  · Hint (hidden := true) "残った掛け算の等式を `induction n` で証明しましょう。"
    induction n
    · simp
    · rename_i k ih
      Hint (hidden := true) "新しく加わる平方数は `((k + 1) ^ 2)` です。和を分け、6を分配してから、帰納法の仮定を逆向きに使います。"
      rw [Finset.sum_range_succ, mul_add 6, ← ih]
      ring

NewTactic simpa

Conclusion "自然数の割り算を含む公式を、**分母が正であること**と**分子が和の6倍であること**に分けて証明しました。帰納段階では `Finset.sum_range_succ` で最後の平方数を取り出し、`← ih` で前の和を置き換えました。`simpa` は別の形の証明でも役立つ便利なタクティクとして利用できます。"
