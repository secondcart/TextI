import Game.Doc.Counterexamples

/--
**Leanでの定理名：** `dvd_trans`

### 数学的な意味

`dvd_trans hab hbc` は、`hab : a ∣ b` と `hbc : b ∣ c` から、`a ∣ c` を示します。

### 使用例

`hab : a ∣ b` と `hbc : b ∣ c` があり、ゴールが `a ∣ c` のとき、次のように書けます。

```lean
exact dvd_trans hab hbc
```

整除関係をつなぎます。

変数や仮定の名前は例です。実際のゴールに合わせて読み替えてください。
-/
TheoremDoc dvd_trans as "整除関係の推移性（dvd_trans）"

/--
**Leanでの定理名：** `le_of_lt`

### 数学的な意味

`le_of_lt h` は、`h : a < b` から `a ≤ b` を示します。例えば、正であるという仮定から非負であることを導けます。

### 使用例

`h : a < b` があり、ゴールが `a ≤ b` のとき、次のように書けます。

```lean
exact le_of_lt h
```

厳密な不等式から弱い不等式を得ます。

変数や仮定の名前は例です。実際のゴールに合わせて読み替えてください。
-/
TheoremDoc le_of_lt as "厳密な不等式から等号を含む不等式を示す（le_of_lt）"

/--
**Leanでの定理名：** `sub_eq_zero`

### 数学的な意味

実数では、`sub_eq_zero` は `b - c = 0 ↔ b = c` を表します。`.mp` で差が0であることから等号を、`.mpr` で等号から差が0であることを示します。

### 使用例

実数 b, c に対し `h : b - c = 0` があるとき、次のように書けます。

```lean
exact sub_eq_zero.mp h
```

ゴール `b = c` を示します。逆方向は `.mpr` です。

変数や仮定の名前は例です。実際のゴールに合わせて読み替えてください。
-/
TheoremDoc sub_eq_zero as "差が0であることと等しいことの同値（sub_eq_zero）"

/--
**Leanでの定義・除去規則名：** `False.elim`

### 数学的な意味

`False.elim h` は、矛盾の証明 `h : False` から、現在のゴールを示します。矛盾が生じる場合を閉じるときに使えます。例えば `ha : a ≠ 0` は `a = 0 → False` なので、`hzero : a = 0` があれば `ha hzero : False` が得られます。その証明を `False.elim` に渡します。

### 使用例

`h : False` があり、任意の命題がゴールのとき、次のように書けます。

```lean
exact False.elim h
```

矛盾から現在のゴールを示します。

変数や仮定の名前は例です。実際のゴールに合わせて読み替えてください。
-/
DefinitionDoc False.elim as "矛盾からゴールを示す（False.elim）"
