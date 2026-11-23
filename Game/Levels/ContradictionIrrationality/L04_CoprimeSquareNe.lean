import Game.Doc.ContradictionIrrationality
import Game.Levels.ContradictionIrrationality.L03_EvenOfEvenSquareNat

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
二つの自然数の両方を割り切る正の整数を公約数と呼びます。たとえば6と10の公約数は1と2なので、最大公約数は2です。Lean では `Nat.gcd p q` が `p` と `q` の最大公約数を表し、`Nat.Coprime p q` は最大公約数が1であることを表します。このとき `p` と `q` は互いに素だといいます。

### 等しいと仮定して調べる
`p ^ 2 ≠ 2 * q ^ 2` を示すため、等しいと仮定して矛盾を導きます。まず、この等式から `p` が偶数になります。次に `p` を2の倍数として書き、得られた等式から `q` も偶数だと示します。すると2は `p` と `q` の公約数になり、最大公約数が1だという仮定と矛盾します。
"

/-- `p` と `q` が互いに素なら、`p ^ 2 ≠ 2 * q ^ 2` が成り立つことを示してください。 -/
Statement coprime_square_ne
    (p q : ℕ) (hcop : Nat.Coprime p q) :
    p ^ 2 ≠ 2 * q ^ 2 := by
  Hint "`intro hsq` で `{p} ^ 2 = 2 * {q} ^ 2` という等式を仮定します。ゴールが `False` に変わるので、この等式から矛盾を導きましょう。"
  intro hsq
  Hint "`{p} ^ 2` は `{q} ^ 2` を2倍した数です。倍数であることは、掛ける数と等式を `⟨掛ける数, 等式⟩` の形で渡して示せます。`have hp2 : 2 ∣ {p} ^ 2 := ⟨{q} ^ 2, {hsq}⟩` と書きましょう。"
  have hp2 : 2 ∣ p ^ 2 := ⟨q ^ 2, hsq⟩
  Hint "前の問題の `even_of_even_square_nat` を使い、`have hp : 2 ∣ {p} := even_of_even_square_nat {p} {hp2}` と書きましょう。これで `{p}` 自体が偶数だと分かります。"
  have hp : 2 ∣ p := even_of_even_square_nat p hp2
  Hint "`obtain ⟨k, rfl⟩ := {hp}` で、2を掛ける数 `k` を取り出します。等式の位置に `rfl` を書くと、得られた等式を使って `{p}` が `2 * k` に置き換わります。"
  obtain ⟨k, rfl⟩ := hp
  Hint "置き換えたあとの `{hsq}` は `(2 * {k}) ^ 2 = 2 * {q} ^ 2` です。左辺を展開して2で割ると、`{q} ^ 2 = 2 * {k} ^ 2` が得られます。`nlinarith` でこの計算を確かめましょう。Typewriter では Ctrl+Enter で改行し、2行目を字下げして入力します。

```lean
have hqeq : {q} ^ 2 = 2 * {k} ^ 2 := by
  nlinarith [{hsq}]
```"
  have hqeq : q ^ 2 = 2 * k ^ 2 := by
    nlinarith [hsq]
  Hint "`{q} ^ 2` が `{k} ^ 2` の2倍であることを、`have hq2 : 2 ∣ {q} ^ 2 := ⟨{k} ^ 2, {hqeq}⟩` で示します。"
  have hq2 : 2 ∣ q ^ 2 := ⟨k ^ 2, hqeq⟩
  Hint "同じ定理をもう一度使います。`have hq : 2 ∣ {q} := even_of_even_square_nat {q} {hq2}` で `{q}` も偶数だと分かります。"
  have hq : 2 ∣ q := even_of_even_square_nat q hq2
  Hint "`Nat.dvd_gcd` は、ある数が二つの数をどちらも割るとき、その最大公約数も割ることを示す定理です。`2 ∣ 2 * {k}` の証明 `⟨{k}, rfl⟩` には、2倍する数 `{k}` と、両辺が同じ等式 `2 * {k} = 2 * {k}` の証明 `rfl` が入っています。この組と `{hq}` を渡し、`have hgcd : 2 ∣ Nat.gcd (2 * {k}) {q} := Nat.dvd_gcd ⟨{k}, rfl⟩ {hq}` と入力しましょう。"
  have hgcd : 2 ∣ Nat.gcd (2 * k) q :=
    Nat.dvd_gcd ⟨k, rfl⟩ hq
  Hint "仮定 `{hcop}` は最大公約数が1であることを表します。`rw [{hcop}] at {hgcd}` で、仮定 `{hgcd}` にある最大公約数を1に置き換えましょう。"
  rw [hcop] at hgcd
  Hint "仮定 `{hgcd}` が `2 ∣ 1` になりました。1が2で割り切れるという数値の矛盾を、`norm_num at {hgcd}` で示しましょう。"
  norm_num at hgcd

NewTactic obtain
NewTheorem Nat.dvd_gcd
NewDefinition Nat.gcd Nat.Coprime

Conclusion "
### 紙の証明
> `p² = 2q²` と仮定する。`p²` は偶数なので `p` も偶数であり、`p = 2k` と書ける。代入して整理すると `q² = 2k²` となる。よって `q` も偶数である。したがって、最大公約数1が2で割り切れることになり、矛盾する。

`obtain` は `p = 2k` と書く段階に、`Nat.dvd_gcd` は公約数2から最大公約数の性質を導く段階に対応します。
"
