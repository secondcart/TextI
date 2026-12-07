import Game.Doc.Induction

/--
**Leanでの定理名：** `Nat.prime_two`

### 数学的な意味

`Nat.prime_two` は、自然数 `2` が素数であることを示す定理です。

### 使用例

ゴールが `Nat.Prime 2` のとき、次のように書けます。

```lean
exact Nat.prime_two
```

ゴールが閉じます。

変数や仮定の名前は例です。実際のゴールに合わせて読み替えてください。
-/
TheoremDoc Nat.prime_two as "2は素数である（Nat.prime_two）"

/-- `decide` は、Lean が計算で真偽を判定できる命題を、その判定結果が真の場合に証明します。具体的な自然数の割り切りや素数性などを確かめるときに使えます。 -/
TacticDoc decide

/--
**Leanでの定義名：** `Odd`

### 数学的な意味

自然数について `Odd n` は、`n = 2 * k + 1` を満たす自然数 `k` が存在するという命題です。

### 使用例

自然数 n と `h : Odd n` があるとき、次のように書けます。

```lean
rcases h with ⟨k, hk⟩
```

自然数 k と `hk : n = 2 * k + 1` を得ます。

変数や仮定の名前は例です。実際のゴールに合わせて読み替えてください。
-/
DefinitionDoc Odd as "奇数であること（Odd）"

/--
**Leanでの定理名：** `continuous_id`

### 数学的な意味

`continuous_id` は、どの入力もそのまま返す恒等関数が連続であることを示します。実数では `Continuous (fun x : ℝ => x)` の証明として使えます。

### 使用例

ゴールが `Continuous (fun x : ℝ => x)` のとき、次のように書けます。

```lean
exact continuous_id
```

恒等関数の連続性を示します。

変数や仮定の名前は例です。実際のゴールに合わせて読み替えてください。
-/
TheoremDoc continuous_id as "恒等関数は連続（continuous_id）"

/-- `rintro ⟨k, hk⟩` は、仮定を受け取って、その中の値とその性質を取り出します。`intro h` と `rcases h with ⟨k, hk⟩` を続けて実行するのと同じ役割です。 -/
TacticDoc rintro
