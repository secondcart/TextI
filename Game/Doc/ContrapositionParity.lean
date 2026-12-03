import Game.Doc.ParityInequalitiesSets
import Game.Mathlib.ContrapositionParity

/-- ゴールが `P` のとき、`by_contra h` は `h : ¬ P` を仮定し、矛盾を表す `False` を示すゴールに切り替えます。 -/
TacticDoc by_contra

/-- ゴールが `P → Q` のとき、`contrapose` は対偶 `¬ Q → ¬ P` を示すゴールに切り替えます。 -/
TacticDoc contrapose

/-- `contrapose!` は `contrapose` と同じく対偶を取ったあと、否定を式の内側へ移して整理します。例えば `x ≠ 0 ∧ x ≠ 1` という結論の否定を扱うとき、`contrapose! +distrib` は「`x = 0` または `x = 1`」という場合分けを可能にします。`+distrib` は論理積の否定を論理和へ分配するための指定です。 -/
TacticDoc «contrapose!» insert "contrapose! +distrib"

/--
**Leanでの定理名：** `pow_two`

### 数学的な意味

`pow_two` は、2乗を同じ数どうしの掛け算で表す定理です。

整数 `n` なら `n ^ 2 = n * n` が成り立ちます。
- `n ^ 2` は `n` の2乗です。
- `n * n` は `n` を2回掛けた積です。
- `rw [pow_two]` と書くと、ゴール中の `n ^ 2` を `n * n` に書き換えられます。

例えば、ゴール `IsEven (n ^ 2)` を `IsEven (n * n)` に書き換えることで、偶数と整数の積についての定理 `even_mul` を使える形になります。

### 使用例

ゴールに `n ^ 2` があるとき、次のように書けます。

```lean
rw [pow_two]
```

2乗を `n * n` に展開します。

変数や仮定の名前は例です。実際のゴールに合わせて読み替えてください。
-/
TheoremDoc pow_two as "2乗は同じ数どうしの積（pow_two）"

/--
**Leanでの定理名：** `mul_comm`

### 数学的な意味

`mul_comm a b` は、整数などの掛け算で `a * b = b * a` が成り立つことを表します。

### 使用例

ゴールに `a * b` があるとき、次のように書けます。

```lean
rw [mul_comm a b]
```

指定した積を `b * a` に書き換えます。

変数や仮定の名前は例です。実際のゴールに合わせて読み替えてください。
-/
TheoremDoc mul_comm as "掛け算の順序を入れ替える（mul_comm）"
