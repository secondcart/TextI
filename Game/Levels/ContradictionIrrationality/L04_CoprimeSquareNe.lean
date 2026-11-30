import Game.Doc.ContradictionIrrationality
import Game.Levels.ContradictionIrrationality.L03_EvenOfEvenSquareNat

-- Flat Proof: allow one-step auxiliary goals in both Statement and Runner.
set_option linter.oldObtain false

/-- `Nat.gcd p q` は自然数 `p` と `q` の最大公約数です。Lean では `Nat.gcd 0 0` は `0` です。 -/
DefinitionDoc Nat.gcd as "最大公約数"

/-- `Nat.Coprime p q` は、`p` と `q` の最大公約数が `1` であることを表します。 -/
DefinitionDoc Nat.Coprime as "互いに素であること"

/-- 互いに素な自然数 `p` と `q` は `p ^ 2 = 2 * q ^ 2` を満たしません。 -/
TheoremDoc coprime_square_ne as "互いに素な自然数の2乗の関係"

World "ContradictionIrrationality"
Level 7
Title "2乗の等式と互いに素であることの矛盾"

Introduction "
### 互いに素な自然数
二つの自然数の両方を割り切る正の整数を公約数と呼びます。たとえば6と10の公約数は1と2なので、最大公約数は2です。Lean では `Nat.gcd p q` が `p` と `q` の最大公約数を表し、`Nat.Coprime p q` は最大公約数が1であることを表します。このとき `p` と `q` は互いに素だといいます。両方が0の場合はすべての正の整数が公約数で最大の正の公約数がないため、Lean は `Nat.gcd 0 0 = 0` と定めています。

### 等しいと仮定して調べる
`p ^ 2 ≠ 2 * q ^ 2` を示すため、等しいと仮定して矛盾を導きます。まず、この等式から `p` が偶数になります。前問の定理を `apply ... at ...` で既に得た事実に適用します。次に、`rcases` で `p = 2 * k` という等式と証人 `k` を取り出し、`rw` で等式を代入して `q` も偶数だと示します。すると2は `p` と `q` の公約数になり、最大公約数が1だという仮定と矛盾します。
"

/-- `p` と `q` が互いに素なら、`p ^ 2 ≠ 2 * q ^ 2` が成り立つことを示してください。 -/
Statement coprime_square_ne
    (p q : ℕ) (hcop : Nat.Coprime p q) :
    p ^ 2 ≠ 2 * q ^ 2 := by
  Hint "`intro hsq` で `{p} ^ 2 = 2 * {q} ^ 2` という等式を仮定します。ゴールが `False` に変わるので、この等式から矛盾を導きましょう。"
  intro hsq
  Hint "`{hsq}` は `{p} ^ 2 = 2 * {q} ^ 2` です。`2 ∣ {p} ^ 2` の証人は `{q} ^ 2` なので、`obtain hp : 2 ∣ {p} ^ 2` の後で `exact ⟨{q} ^ 2, {hsq}⟩` と書きましょう。"
  obtain hp : 2 ∣ p ^ 2
  exact ⟨q ^ 2, hsq⟩
  Hint "`{hp} : 2 ∣ {p} ^ 2` に、前問の定理 `even_of_even_square_nat` を適用しましょう。これまでの `apply 定理名` はゴールを変えましたが、`apply 定理名 at 仮定名` はその仮定に定理を適用します。`apply even_of_even_square_nat at {hp}` とすると `{hp}` が `2 ∣ {p}` になります。"
  apply even_of_even_square_nat at hp
  Hint "`{hp} : 2 ∣ {p}` は、ある自然数 `k` が存在して `{p} = 2 * k` となることです。これまでに使った `rcases` で、この証人と等式を取り出しましょう。`rcases {hp} with ⟨k, hk⟩` と書くと、`k : ℕ` と `hk : {p} = 2 * k` が得られます。"
  rcases hp with ⟨k, hk⟩
  Hint "取り出した `{hk} : {p} = 2 * {k}` を、等式 `{hsq}` に代入します。`rw [{hk}] at {hsq}` とすると、`{hsq}` は `(2 * {k}) ^ 2 = 2 * {q} ^ 2` に変わります。"
  rw [hk] at hsq
  Hint "書き換えた `{hsq}` を整理すると、`{q} ^ 2 = 2 * {k} ^ 2` が得られます。`obtain hqeq : {q} ^ 2 = 2 * {k} ^ 2` と書いて、次の手で `nlinarith [{hsq}]` で計算しましょう。"
  obtain hqeq : q ^ 2 = 2 * k ^ 2
  nlinarith [hsq]
  Hint "今度は `2 ∣ {q} ^ 2` を示します。2倍する数 `{k} ^ 2` と、すでに得た等式 `{hqeq}` を使いましょう。"
  obtain hq : 2 ∣ q ^ 2
  exact ⟨k ^ 2, hqeq⟩
  Hint "先ほどと同様に、`apply even_of_even_square_nat at {hq}` と書きましょう。すると `{hq}` が `2 ∣ {q} ^ 2` から `2 ∣ {q}` に変わります。"
  apply even_of_even_square_nat at hq
  Hint "`Nat.dvd_gcd` は、公約数が最大公約数を割るという定理です。`obtain hgcd : 2 ∣ Nat.gcd {p} {q}` を作り、`apply Nat.dvd_gcd` で2つのゴールに分けます。最初の `2 ∣ {p}` は取り出した証人と等式 `⟨{k}, {hk}⟩` で示し、2つ目の `2 ∣ {q}` は `{hq}` で示しましょう。"
  obtain hgcd : 2 ∣ Nat.gcd p q
  apply Nat.dvd_gcd
  exact ⟨k, hk⟩
  exact hq
  Hint "仮定 `{hcop}` は最大公約数が1であることを表します。`rw [{hcop}] at {hgcd}` で、仮定 `{hgcd}` にある最大公約数を1に置き換えましょう。"
  rw [hcop] at hgcd
  Hint "仮定 `{hgcd}` が `2 ∣ 1` になりました。1が2で割り切れるという数値の矛盾を、`norm_num at {hgcd}` で示しましょう。"
  norm_num at hgcd

NewTheorem Nat.dvd_gcd
NewDefinition Nat.gcd Nat.Coprime

Conclusion "
### 紙の証明
> `p² = 2q²` と仮定する。`p²` は偶数なので `p` も偶数であり、`p = 2k` と書ける。代入して整理すると `q² = 2k²` となる。よって `q` も偶数である。したがって、最大公約数1が2で割り切れることになり、矛盾する。

`apply even_of_even_square_nat at hp` は、既に証明した `2 ∣ p ^ 2` に定理を適用し、同じ名前 `hp` で `2 ∣ p` を得ます。`rcases hp with ⟨k, hk⟩` で証人 `k` と等式 `hk : p = 2 * k` を取り出し、`rw [hk] at hsq` で元の等式に代入します。さらに `⟨k, hk⟩` を使って `2 ∣ p` を示し、`Nat.dvd_gcd` によって最大公約数も2で割り切れることを導きます。

### 別の書き方：`obtain`
今回の `rcases hp with ⟨k, hk⟩` は、`obtain ⟨k, hk⟩ := hp` と書いても同じように証人と等式を取り出せます。今回は既習の `rcases` を使えば十分です。`obtain` は別の書き方として知っておきましょう。
"
