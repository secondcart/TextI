import Game.Levels.ComprehensiveReview.L10_FiveDvdSquare


/--
**Leanでの定理名：** `coprime_square_five_ne`

### 数学的な意味

互いに素な自然数 `p` と `q` は `p ^ 2 = 5 * q ^ 2` を満たせません。

### 使用例

自然数 p, q に対しゴールが `p ^ 2 ≠ 5 * q ^ 2` のとき、次のように書けます。

```lean
apply coprime_square_five_ne
```

`Nat.Coprime p q` を示します。

変数や仮定の名前は例です。実際のゴールに合わせて読み替えてください。
-/
TheoremDoc coprime_square_five_ne as "互いに素な二数について平方の比は5にならない（coprime_square_five_ne）"

World "ComprehensiveReview"
Level 11
Title "平方の等式から互いに素という仮定との矛盾を導く"

Introduction "
`Nat.Coprime p q` は、二つの自然数の最大公約数が1であるという意味です。`p ^ 2 = 5 * q ^ 2` を仮定し、まず `p` が5で割り切れることを前問から導きます。次に、同じ性質を `q` に使える等式を作りましょう。
"

/-- 互いに素な自然数 `p` と `q` について、`p ^ 2 = 5 * q ^ 2` が成り立たないと示してください。 -/
Statement coprime_square_five_ne (p q : ℕ) (hcop : Nat.Coprime p q) :
    p ^ 2 ≠ 5 * q ^ 2 := by
  Hint (hidden := true) "等式の右辺は5の倍数です。前問を使うと、`p` 自身も5の倍数に書けます。"
  intro h
  Hint (hidden := true) (strict := true) "次に必要な補助命題を証明します。`have hp2 : 5 ∣ {p} ^ 2 := by exact ⟨{q} ^ 2, {h}⟩` と入力しましょう。名前は自由に付けられます。"
  have hp2 : 5 ∣ p ^ 2 := by exact ⟨q ^ 2, h⟩
  Hint (hidden := true) (strict := true) "次に必要な補助命題を証明します。`have hp : 5 ∣ {p} := by exact five_dvd_of_square_nat {p} {hp2}` と入力しましょう。名前は自由に付けられます。"
  have hp : 5 ∣ p := by exact five_dvd_of_square_nat p hp2
  Hint (hidden := true) (strict := true) "`rcases {hp} with ⟨k, hk⟩` で証人と等式を取り出しましょう。"
  rcases hp with ⟨k, hk⟩
  Hint (hidden := true) (strict := true) "`rw [{hk}] at {h}` で平方の等式に `{p} = 5 * {k}` を代入しましょう。"
  rw [hk] at h
  Hint (hidden := true) (strict := true) "`have hid : (5 * {k}) ^ 2 = 5 * (5 * {k} ^ 2) := by ring` と書きましょう。"
  have hid : (5 * k) ^ 2 = 5 * (5 * k ^ 2) := by ring
  Hint (hidden := true) (strict := true) "次に必要な補助命題を証明します。`have hqeq : {q} ^ 2 = 5 * {k} ^ 2 := by linarith only [{h}, {hid}]` と入力しましょう。名前は自由に付けられます。"
  have hqeq : q ^ 2 = 5 * k ^ 2 := by linarith only [h, hid]
  Hint (hidden := true) (strict := true) "次に必要な補助命題を証明します。`have hq2 : 5 ∣ {q} ^ 2 := by exact ⟨{k} ^ 2, {hqeq}⟩` と入力しましょう。名前は自由に付けられます。"
  have hq2 : 5 ∣ q ^ 2 := by exact ⟨k ^ 2, hqeq⟩
  Hint (hidden := true) (strict := true) "次に必要な補助命題を証明します。`have hq : 5 ∣ {q} := by exact five_dvd_of_square_nat {q} {hq2}` と入力しましょう。名前は自由に付けられます。"
  have hq : 5 ∣ q := by exact five_dvd_of_square_nat q hq2
  Hint (hidden := true) (strict := true) "5は両方の数を割り切ります。`⟨{k}, {hk}⟩` と `{hq}` を `Nat.dvd_gcd` に渡し、`have hgcd : 5 ∣ Nat.gcd {p} {q} := by exact Nat.dvd_gcd ⟨{k}, {hk}⟩ {hq}` と書きましょう。"
  have hgcd : 5 ∣ Nat.gcd p q := by exact Nat.dvd_gcd ⟨k, hk⟩ hq
  Hint (hidden := true) (strict := true) "次に必要な補助命題を証明します。`have hgcd_one : Nat.gcd {p} {q} = 1 := by exact {hcop}` と入力しましょう。名前は自由に付けられます。"
  have hgcd_one : Nat.gcd p q = 1 := by exact hcop
  Hint (hidden := true) (strict := true) "手元の等式や定理を使って書き換えましょう。`rw [{hgcd_one}] at {hgcd}` と入力します。"
  rw [hgcd_one] at hgcd
  Hint (hidden := true) (strict := true) "`norm_num at {hgcd}` で `5 ∣ 1` から矛盾を示しましょう。"
  norm_num at hgcd

Conclusion "5が分子と分母の両方を割ると分かりました。その結果は、最大公約数が1という仮定と矛盾します。"
