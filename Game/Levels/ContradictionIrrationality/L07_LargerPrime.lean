import Game.Doc.ContradictionIrrationality
import Mathlib.Data.Nat.Factorial.Basic


/--
**Leanでの定義名：** `Nat.Prime`

### 数学的な意味

`Nat.Prime n` は、自然数 `n` が素数であることを表します。素数は2以上で、正の約数が1と自身だけです。

### 式の書き方（タクティクではありません）

自然数 n が素数であるという命題を書くとき、次のように書けます。

```lean
Nat.Prime n
```

命題を表す式です。例えば `Nat.Prime 2` がゴールなら `exact Nat.prime_two` が使えます（解放後）。

変数や仮定の名前は例です。実際のゴールに合わせて読み替えてください。
-/
DefinitionDoc Nat.Prime as "素数の定義（Nat.Prime）"

/--
**Leanでの定義名：** `Nat.factorial`

### 数学的な意味

`n.factorial` は `1` から `n` までの自然数の積です。`0.factorial = 1` です。

### 式の書き方（タクティクではありません）

自然数 n の階乗を式に書くとき、次のように書けます。

```lean
Nat.factorial n
```

`n.factorial` と同じ自然数を表す式です。単独のタクティクではありません。

変数や仮定の名前は例です。実際のゴールに合わせて読み替えてください。
-/
DefinitionDoc Nat.factorial as "自然数の階乗（Nat.factorial）"

/--
**Leanでの定義名：** `Nat.minFac`

### 数学的な意味

`n.minFac` は `n ≥ 2` のとき、`n` を割るもっとも小さい素数です。

### 式の書き方（タクティクではありません）

自然数 n の最小素因数を式に書くとき（n ≥ 2）、次のように書けます。

```lean
Nat.minFac n
```

自然数を表す式です。単独のタクティクではありません。

変数や仮定の名前は例です。実際のゴールに合わせて読み替えてください。
-/
DefinitionDoc Nat.minFac as "最小の素因数（Nat.minFac）"

/--
**Leanでの定理名：** `Nat.factorial_pos`

### 数学的な意味

`Nat.factorial_pos n` は、`n.factorial > 0` を示します。

### 使用例

自然数 n に対しゴールが `0 < n.factorial` のとき、次のように書けます。

```lean
exact Nat.factorial_pos n
```

階乗の正値性を示します。

変数や仮定の名前は例です。実際のゴールに合わせて読み替えてください。
-/
TheoremDoc Nat.factorial_pos as "階乗は正（Nat.factorial_pos）"

/--
**Leanでの定理名：** `Nat.dvd_factorial`

### 数学的な意味

`Nat.dvd_factorial hm hmn` は、`0 < m` と `m ≤ n` から `m ∣ n.factorial` を示します。

### 使用例

自然数 m, n に対しゴールが `m ∣ n.factorial` のとき、次のように書けます。

```lean
apply Nat.dvd_factorial
```

`0 < m` と `m ≤ n` を示します。

変数や仮定の名前は例です。実際のゴールに合わせて読み替えてください。
-/
TheoremDoc Nat.dvd_factorial as "1からnまでの自然数はnの階乗を割る（Nat.dvd_factorial）"

/--
**Leanでの定理名：** `Nat.minFac_prime`

### 数学的な意味

`Nat.minFac_prime h` は `h : n ≠ 1` から、最小の素因数 `n.minFac` が素数であると示します。

### 使用例

自然数 n に対しゴールが `Nat.Prime n.minFac` のとき、次のように書けます。

```lean
apply Nat.minFac_prime
```

`n ≠ 1` を示します。

変数や仮定の名前は例です。実際のゴールに合わせて読み替えてください。
-/
TheoremDoc Nat.minFac_prime as "最小の素因数は素数（Nat.minFac_prime）"

/--
**Leanでの定理名：** `Nat.minFac_dvd`

### 数学的な意味

`Nat.minFac_dvd n` は `n.minFac ∣ n` を示します。

### 使用例

自然数 n に対しゴールが `n.minFac ∣ n` のとき、次のように書けます。

```lean
exact Nat.minFac_dvd n
```

最小素因数の整除を示します。

変数や仮定の名前は例です。実際のゴールに合わせて読み替えてください。
-/
TheoremDoc Nat.minFac_dvd as "最小の素因数は元の数を割る（Nat.minFac_dvd）"

/--
**Leanでの定理名：** `Nat.Prime.pos`

### 数学的な意味

`Nat.Prime.pos hp` は素数が正であることを示します。

### 使用例

`hp : Nat.Prime p` があるとき、次のように書けます。

```lean
exact Nat.Prime.pos hp
```

ゴール `0 < p` を示します。

変数や仮定の名前は例です。実際のゴールに合わせて読み替えてください。
-/
TheoremDoc Nat.Prime.pos as "素数は正（Nat.Prime.pos）"

/--
**Leanでの定理名：** `Nat.Prime.one_lt`

### 数学的な意味

`Nat.Prime.one_lt hp` は素数が1より大きいことを示します。

### 使用例

`hp : Nat.Prime p` があるとき、次のように書けます。

```lean
exact Nat.Prime.one_lt hp
```

ゴール `1 < p` を示します。

変数や仮定の名前は例です。実際のゴールに合わせて読み替えてください。
-/
TheoremDoc Nat.Prime.one_lt as "素数は1より大きい（Nat.Prime.one_lt）"

/--
**Leanでの定理名：** `Nat.dvd_add_right`

### 数学的な意味

`Nat.dvd_add_right h` は `h : a ∣ b` のもとで `a ∣ b + c ↔ a ∣ c` を示します。

### 使用例

自然数 a, b, c と `h : a ∣ b`、`hs : a ∣ b + c` があるとき、次のように書けます。

```lean
exact (Nat.dvd_add_right h).mp hs
```

ゴール `a ∣ c` を示します。

変数や仮定の名前は例です。実際のゴールに合わせて読み替えてください。
-/
TheoremDoc Nat.dvd_add_right as "共通の倍数を足し引きして整除を調べる（Nat.dvd_add_right）"

/--
**Leanでの定理名：** `Nat.dvd_one`

### 数学的な意味

`Nat.dvd_one` は自然数について `p ∣ 1 ↔ p = 1` を示します。

### 使用例

自然数 p と `h : p ∣ 1` があるとき、次のように書けます。

```lean
exact Nat.dvd_one.mp h
```

ゴール `p = 1` を示します。

変数や仮定の名前は例です。実際のゴールに合わせて読み替えてください。
-/
TheoremDoc Nat.dvd_one as "1を割り切る自然数は1（Nat.dvd_one）"

/--
`refine` は証明の分かっている部分を渡し、`?_` の部分を新しいゴールとして残します。

例えば `refine ⟨x, hx, ?_⟩` は、存在と一意性の証明で証人とその条件を渡し、一意性を残す書き方です。`⟨...⟩` は組を作る記法であり、`refine` に必須ではありません。

定理を部分的に適用することもできます。発展的な例として、`a ≤ c` がゴールのとき、`refine le_trans (b := t) ?_ ?_` は中間の値 `b` に `t` を指定し、`a ≤ t` と `t ≤ c` を残します。`(b := t)` は定理の引数を名前で指定する記法です（`le_trans` の解放後に使えます）。二つの不等式を `have` で示して `exact le_trans hab hbc` とつなぐ方法でも構いません。
-/
TacticDoc refine

World "ContradictionIrrationality"
Level 11
Title "ユークリッドの方法で大きい素数を見つける"

Introduction "
### 長い証明を三段階で読む
① N!+1 が2以上であることから素因数 p を選ぶ。② 素数の上限を仮定すると p≤N なので p は N! も割る。③ 二つの倍数の差1も p が割ることになり、素数の条件と矛盾する。各段階が使う定理を確認しましょう。

### 素数に上限があると仮定すると？
`Nat.Prime p` は自然数 `p` が素数であるという命題です。ここでは、**どんな自然数 `N` よりも大きい素数が存在する**ことを示します。

今回は背理法を使います。もしこの主張が成り立たなければ、**すべての素数がある自然数 `N` 以下**ということになります。まず、この仮定をLeanで取り出しましょう。

次に、数学では `X = N! + 1` と置きます。`N!` は `1` から `N` までの自然数の積（階乗）で、Leanでは `N.factorial` と書きます（`0! = 1`）。`X` は2以上なので、少なくとも一つ素因数を持ちます。Leanでは `X` という略記を新しく導入せず、`N.factorial + 1` とそのまま書きます。

**`N! + 1` 自体が素数とは限りません。** 素数の場合と合成数の場合に分けず、`(N.factorial + 1).minFac`（最小の素因数）を利用します。そこからどんな矛盾が得られるか考えましょう。

この問題は発展課題です。新しい定理の名前を暗記する必要はありません。Theorems タブと、必要なときに開けるヒントを使って構いません。
"
/-- どの自然数 `N` に対しても、`N` より大きい素数があることを示してください。 -/
Statement : ∀ N : ℕ, ∃ p : ℕ, Nat.Prime p ∧ N < p := by
  Hint "背理法を使います。`by_contra h` で主張を否定してから、`push Not at h` で否定を内側に移しましょう。"
  by_contra h
  push Not at h
  Hint "`{h}` は『素数をすべて上から抑える自然数が存在する』という意味になりました。`rcases {h} with ⟨N, hN⟩` で、その自然数 `N` と性質 `hN` を取り出します。"
  rcases h with ⟨N, hN⟩

  Hint (hidden := true) (strict := true) "次は `{N}.factorial + 1` の最小素因数を考えます。`Nat.factorial_pos` から `{N}.factorial > 0` を示せます。すると `{N}.factorial + 1 ≠ 1` となり、`Nat.minFac_prime` が使えます。`have hpos : 0 < {N}.factorial := by apply Nat.factorial_pos` と書きましょう。"
  have hpos : 0 < N.factorial := by apply Nat.factorial_pos
  Hint (hidden := true) (strict := true) "次に必要な補助命題を証明します。`have hM : {N}.factorial + 1 ≠ 1 := by omega` と入力しましょう。名前は自由に付けられます。"
  have hM : N.factorial + 1 ≠ 1 := by omega
  Hint (hidden := true) (strict := true) "次に必要な補助命題を証明します。`have hp : Nat.Prime ({N}.factorial + 1).minFac := by apply Nat.minFac_prime; exact {hM}` と入力しましょう。名前は自由に付けられます。"
  have hp : Nat.Prime (N.factorial + 1).minFac := by apply Nat.minFac_prime; exact hM

  Hint (hidden := true) (strict := true) "`{hp}` は、選んだ最小素因数が素数だという事実です。すべての素数が `{N}` 以下という仮定 `{hN}` に `apply {hN}`、`exact {hp}` で当てはめましょう。`have hle : ({N}.factorial + 1).minFac ≤ {N} := by apply {hN}; exact {hp}` と書きましょう。"
  have hle : (N.factorial + 1).minFac ≤ N := by apply hN; exact hp

  Hint (hidden := true) (strict := true) "素数 `p` が正で `p ≤ {N}` なら、`Nat.dvd_factorial` により `p ∣ {N}.factorial` です。また `Nat.minFac_dvd` により、選んだ素因数は `{N}.factorial + 1` を割ります。`have h1 : ({N}.factorial + 1).minFac ∣ {N}.factorial := by apply Nat.dvd_factorial; apply Nat.Prime.pos; exact {hp}; exact {hle}` と書きましょう。"
  have h1 : (N.factorial + 1).minFac ∣ N.factorial := by apply Nat.dvd_factorial; apply Nat.Prime.pos; exact hp; exact hle
  Hint (hidden := true) (strict := true) "次に必要な補助命題を証明します。`have h2 : ({N}.factorial + 1).minFac ∣ {N}.factorial + 1 := by apply Nat.minFac_dvd` と入力しましょう。名前は自由に付けられます。"
  have h2 : (N.factorial + 1).minFac ∣ N.factorial + 1 := by apply Nat.minFac_dvd

  Hint (hidden := true) (strict := true) "同じ数が `{N}.factorial` と `{N}.factorial + 1` を割るなら、差の1も割ります。`Nat.dvd_add_right` の同値を使って `h3` を示し、その後 `Nat.dvd_one` と素数の性質を合わせて矛盾を導きましょう。`have h3 : ({N}.factorial + 1).minFac ∣ 1 := by apply (Nat.dvd_add_right {h1}).mp; exact {h2}` と書きましょう。"
  have h3 : (N.factorial + 1).minFac ∣ 1 := by apply (Nat.dvd_add_right h1).mp; exact h2
  Hint (hidden := true) (strict := true) "次に必要な補助命題を証明します。`have hone : ({N}.factorial + 1).minFac = 1 := by apply Nat.dvd_one.mp; exact {h3}` と入力しましょう。名前は自由に付けられます。"
  have hone : (N.factorial + 1).minFac = 1 := by apply Nat.dvd_one.mp; exact h3
  Hint (hidden := true) (strict := true) "次に必要な補助命題を証明します。`have hlt : 1 < ({N}.factorial + 1).minFac := by apply Nat.Prime.one_lt; exact {hp}` と入力しましょう。名前は自由に付けられます。"
  have hlt : 1 < (N.factorial + 1).minFac := by apply Nat.Prime.one_lt; exact hp
  Hint (hidden := true) (strict := true) "現在のゴールと仮定を確認し、`omega` で示しましょう。"
  omega

NewTactic refine
NewTheorem Nat.factorial_pos Nat.dvd_factorial Nat.minFac_prime Nat.minFac_dvd Nat.Prime.pos Nat.Prime.one_lt Nat.dvd_add_right Nat.dvd_one
NewDefinition Nat.Prime Nat.factorial Nat.minFac

Conclusion "
### 今回の証明：素数に上限があると仮定する
> 『どんな自然数よりも大きい素数がある』が偽だと仮定する。すると、すべての素数が `N` 以下となる自然数 `N` が存在する。`X = N! + 1 ≥ 2` とし、その素因数 `p` を取る。仮定より `p ≤ N` なので `p ∣ N!` である。一方、素因数の定義から `p ∣ N! + 1` である。したがって `p ∣ 1` となるが、素数は1より大きいので矛盾する。

Leanでは最初に `by_contra h`、`push Not at h`、`rcases h with ⟨N, hN⟩` と進めました。`push Not at h` は、否定を仮定 `h` の内側に移す書き方です。続く `apply hN`、`exact hp` は、選んだ素因数が素数なので `N` 以下であると示す部分に対応します。

`Nat.minFac_prime` と `Nat.minFac_dvd` は、最小素因数が素数であり、元の数を割り切ることを保証します。`Nat.dvd_factorial` は `p ≤ N` から階乗の整除を示し、`Nat.dvd_add_right` は差の1へ帰着させます。

### 別解：任意のNから、Nより大きい素数を構成する
背理法を冒頭から使わず、任意の `N` を取り、`N! + 1` の最小素因数が `N` より大きいことを示しても証明できます。次は直接構成する別解です。`refine` は、証人と一部の証明を指定し、残りのゴールだけを `?_` として残すタクティクです。

```lean
intro N
have hpos : 0 < N.factorial := by apply Nat.factorial_pos
have hM : N.factorial + 1 ≠ 1 := by omega
have hp : Nat.Prime (N.factorial + 1).minFac := by apply Nat.minFac_prime; exact hM
refine ⟨(N.factorial + 1).minFac, hp, ?_⟩
by_contra h
have hle : (N.factorial + 1).minFac ≤ N := by omega
have h1 : (N.factorial + 1).minFac ∣ N.factorial := by apply Nat.dvd_factorial; apply Nat.Prime.pos; exact hp; exact hle
have h2 : (N.factorial + 1).minFac ∣ N.factorial + 1 := by apply Nat.minFac_dvd
have h3 : (N.factorial + 1).minFac ∣ 1 := by apply (Nat.dvd_add_right h1).mp; exact h2
have hone : (N.factorial + 1).minFac = 1 := by apply Nat.dvd_one.mp; exact h3
have hlt : 1 < (N.factorial + 1).minFac := by apply Nat.Prime.one_lt; exact hp
omega
```

どちらも `N! + 1` の素因数を使い、両方を割る自然数は差の1も割るので1に限られます。一方、選んだ p は素数で1より大きいため矛盾します。N!+1 自体が素数である必要はありません。証明の出発点が異なることに注目しましょう。
"
