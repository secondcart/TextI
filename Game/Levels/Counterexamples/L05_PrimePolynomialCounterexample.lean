import Game.Doc.Counterexamples
import Game.Mathlib.ContradictionIrrationality


/--
**Leanでの定理名：** `Nat.not_prime_mul`

### 数学的な意味

`Nat.not_prime_mul ha hb` は、二つの自然数がどちらも1と異なるとき、その積が素数でないことを示します。

### 使用例

自然数 a, b に対しゴールが `¬ Nat.Prime (a * b)` のとき、次のように書けます。

```lean
apply Nat.not_prime_mul
```

`a ≠ 1` と `b ≠ 1` を示します。

変数や仮定の名前は例です。実際のゴールに合わせて読み替えてください。
-/
TheoremDoc Nat.not_prime_mul as "1でない二因子の積は素数でない（Nat.not_prime_mul）"

World "Counterexamples"
Level 5
Title "40を反例にして素数についての主張を否定する"

Introduction "
### 因数から反例を確かめる
`Nat.not_prime_mul` は、1と異なる二つの自然数の積が素数ではないことを示す定理です。今回は前問の計算とこの定理を組み合わせます。

`∀ n : ℕ, Nat.Prime (n ^ 2 + n + 41)` は、どの自然数を代入しても式の値が素数になるという主張です。前問で計算したように、40を代入すると `41 * 41` となります。41は1と異なるので、これは素数の条件に反します。
"

/-- `40` を使い、式がすべての自然数で素数になるという主張を否定してください。 -/
Statement : ¬ (∀ n : ℕ, Nat.Prime (n ^ 2 + n + 41)) := by
  Hint "`intro h` で、どの自然数を代入しても値が素数だと仮定します。"
  intro h
  Hint (strict := true) "補助命題は証明と一緒に入力します。`have hp : Nat.Prime ((40 : ℕ) ^ 2 + 40 + 41) := by apply {h}` と書きましょう。完了すると名前の付いた事実を元のゴールで利用できます。"
  have hp : Nat.Prime ((40 : ℕ) ^ 2 + 40 + 41) := by apply h
  Hint (strict := true) "補助命題は証明と一緒に入力します。`have hf : (40 : ℕ) ^ 2 + 40 + 41 = 41 * 41 := by norm_num` と書きましょう。完了すると名前の付いた事実を元のゴールで利用できます。"
  have hf : (40 : ℕ) ^ 2 + 40 + 41 = 41 * 41 := by norm_num
  Hint "`rw [{hf}] at {hp}` で、素数だと主張している数を積の形に変えます。"
  rw [hf] at hp
  Hint (strict := true) "`Nat.not_prime_mul` は、両因子が1でない積が素数ではないと示す定理です。補助命題は証明と一緒に入力します。`have hn : ¬ Nat.Prime (41 * 41) := by apply Nat.not_prime_mul; norm_num; norm_num` と書きましょう。完了すると名前の付いた事実を元のゴールで利用できます。"
  have hn : ¬ Nat.Prime (41 * 41) := by apply Nat.not_prime_mul; norm_num; norm_num
  Hint (hidden := true) (strict := true) "今のゴールを示すために、使える仮定や定理を適用します。`apply {hn}` と入力しましょう。"
  apply hn
  exact hp

NewTheorem Nat.not_prime_mul

Conclusion "
紙では、40を代入した値が41²になると計算します。41²は1と自分自身のほかに約数41を持つため、素数ではありません。一つの反例で、すべての自然数についての主張を否定できます。
"
