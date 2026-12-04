import Game.Levels.ContradictionIrrationality.L04_CoprimeSquareNe
import Game.Levels.ContradictionIrrationality.L13_ThreeDvdNat


/--
**Leanでの定理名：** `coprime_square_three_ne`

### 数学的な意味

互いに素な自然数 `p` と `q` は `p ^ 2 = 3 * q ^ 2` を満たしません。

### 使用例

自然数 p, q に対しゴールが `p ^ 2 ≠ 3 * q ^ 2` のとき、次のように書けます。

```lean
apply coprime_square_three_ne
```

`Nat.Coprime p q` を示します。

変数や仮定の名前は例です。実際のゴールに合わせて読み替えてください。
-/
TheoremDoc coprime_square_three_ne as "互いに素な分子と分母の平方は3倍の関係にならない（coprime_square_three_ne）"

World "ContradictionIrrationality"
Level 13
Title "3倍の等式は互いに素な条件と矛盾する"

Introduction "
### 分子と分母の共通の約数を探す
`p ^ 2 = 3 * q ^ 2` を仮定すると、`p ^ 2` は3の倍数です。前の問題で証明した定理を使い、`p` を3の倍数として書けます。続けて、もとの等式から `q` について何が分かるか考えましょう。

第7問では、2を使って同じ形の矛盾を導きました。今回は3を共通の約数として取り出します。第7問と同様に `rcases` で証人と等式を取り出し、`rw` で平方の等式に代入しましょう。
"

/-- `p` と `q` が互いに素なら、`p ^ 2 ≠ 3 * q ^ 2` が成り立つことを示してください。 -/
Statement coprime_square_three_ne (p q : ℕ) (hcop : Nat.Coprime p q) :
    p ^ 2 ≠ 3 * q ^ 2 := by
  Hint (hidden := true) "まず `intro hsq` で等式を仮定します。`p² = 3q²` から `3 ∣ p²` を示し、前問の `three_dvd_nat` で `3 ∣ p` を導きましょう。"
  intro hsq
  Hint (hidden := true) (strict := true) "次に必要な補助命題を証明します。`have hp2 : 3 ∣ {p} ^ 2 := by exact ⟨{q} ^ 2, {hsq}⟩` と入力しましょう。名前は自由に付けられます。"
  have hp2 : 3 ∣ p ^ 2 := by exact ⟨q ^ 2, hsq⟩
  Hint (hidden := true) (strict := true) "次に必要な補助命題を証明します。`have hp : 3 ∣ {p} := by apply three_dvd_nat; exact {hp2}` と入力しましょう。名前は自由に付けられます。"
  have hp : 3 ∣ p := by apply three_dvd_nat; exact hp2
  Hint (hidden := true) (strict := true) "`{hp} : 3 ∣ {p}` から `rcases {hp} with ⟨k, hk⟩` で証人 k と等式 hk を取り出しましょう。"
  rcases hp with ⟨k, hk⟩
  Hint (hidden := true) (strict := true) "`rw [{hk}] at {hsq}` で平方の等式に `{p} = 3 * {k}` を代入しましょう。`{hcop}` はそのまま残します。"
  rw [hk] at hsq
  Hint (hidden := true) (strict := true) "`(3 * {k}) ^ 2 = 9 * {k} ^ 2` と展開すると、もとの等式を整理して `{q} ^ 2` が3の倍数だと分かります。第7問で使った、平方から元の数へ進む手順を繰り返しましょう。補助命題は証明と一緒に入力します。`have hscaled : (3 * {k}) ^ 2 = 9 * {k} ^ 2 := by ring` と書きましょう。完了すると名前の付いた事実を元のゴールで利用できます。"
  have hscaled : (3 * k) ^ 2 = 9 * k ^ 2 := by ring
  Hint (hidden := true) (strict := true) "次に必要な補助命題を証明します。`have hqeq : {q} ^ 2 = 3 * {k} ^ 2 := by linarith only [{hscaled}, {hsq}]` と入力しましょう。名前は自由に付けられます。"
  have hqeq : q ^ 2 = 3 * k ^ 2 := by linarith only [hscaled, hsq]
  Hint (hidden := true) (strict := true) "次に必要な補助命題を証明します。`have hq2 : 3 ∣ {q} ^ 2 := by exact ⟨{k} ^ 2, {hqeq}⟩` と入力しましょう。名前は自由に付けられます。"
  have hq2 : 3 ∣ q ^ 2 := by exact ⟨k ^ 2, hqeq⟩
  Hint (hidden := true) (strict := true) "次に必要な補助命題を証明します。`have hq : 3 ∣ {q} := by apply three_dvd_nat; exact {hq2}` と入力しましょう。名前は自由に付けられます。"
  have hq : 3 ∣ q := by apply three_dvd_nat; exact hq2
  Hint (hidden := true) (strict := true) "`3` が `{p}` と `{q}` の両方を割るので、`Nat.dvd_gcd` を使いましょう。`⟨{k}, {hk}⟩` は `3 ∣ {p}` の証明です。補助命題は証明と一緒に入力します。`have hgcd : 3 ∣ Nat.gcd {p} {q} := by apply Nat.dvd_gcd; exact ⟨{k}, {hk}⟩; exact {hq}` と書きましょう。完了すると名前の付いた事実を元のゴールで利用できます。"
  have hgcd : 3 ∣ Nat.gcd p q := by apply Nat.dvd_gcd; exact ⟨k, hk⟩; exact hq
  Hint (hidden := true) (strict := true) "手元の等式や定理を使って書き換えましょう。`rw [{hcop}] at {hgcd}` と入力します。"
  rw [hcop] at hgcd
  Hint (hidden := true) (strict := true) "`{hgcd} : 3 ∣ 1` は成り立ちません。`norm_num at {hgcd}` で矛盾を示しましょう。"
  norm_num at hgcd

Conclusion "第7問では `p² = 2q²` から2を共通の約数に取りました。今回は `p² = 3q²` から3を共通の約数に取ります。`p = 3k` を代入して整理すると `q² = 3k²`、よって `q` も3の倍数です。3が最大公約数1を割ることになり矛盾します。第7問と同じ証明構造が使われています。"
