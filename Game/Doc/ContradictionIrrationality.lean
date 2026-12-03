import Game.Doc.ContrapositionParity
import Game.Mathlib.ContradictionIrrationality

/-- `classical` は、証明の中で命題の真偽を古典論理で場合分けできるようにします。`by_contra h` はタクティク自身が背理法を適用するので、単独で使えます。 -/
TacticDoc classical

/-- `rfl` は、等式の左右が定義上同じになるときに、その等式を証明します。例えば `n = n` のようなゴールを閉じられます。同値の左右が定義上同じ命題である場合にも `rfl` を使えることがあります。 -/
TacticDoc rfl

/--
**Leanでの定理名：** `Nat.dvd_gcd`

### 数学的な意味

自然数 `d` が `p` と `q` の両方を割り切るなら、`d` はその最大公約数 `Nat.gcd p q` も割り切ります。

### 使用例

自然数 d, p, q についてゴールが `d ∣ Nat.gcd p q` のとき、次のように書けます。

```lean
apply Nat.dvd_gcd
```

`d ∣ p` と `d ∣ q` をそれぞれ示します。

変数や仮定の名前は例です。実際のゴールに合わせて読み替えてください。
-/
TheoremDoc Nat.dvd_gcd as "公約数は最大公約数を割り切る（Nat.dvd_gcd）"

/-- `exact_mod_cast h` は、数が自然数・整数・実数などの別の型に移されていても、等号や不等号、整除の関係を保てるときに、`h` を使ってゴールを示します。 -/
TacticDoc exact_mod_cast

/--
**Leanでの定理名：** `Nat.prime_three`

### 数学的な意味

`Nat.prime_three` は、自然数 `3` が素数であることを示します。

### 使用例

ゴールが `Nat.Prime 3` のとき、次のように書けます。

```lean
exact Nat.prime_three
```

ゴールが閉じます。

変数や仮定の名前は例です。実際のゴールに合わせて読み替えてください。
-/
TheoremDoc Nat.prime_three as "3は素数（Nat.prime_three）"
