import Game.Doc.ContradictionIrrationality

/--
**Leanでの定理名：** `isEven_iff_two_dvd`

### 数学的な意味

整数が偶数であることと、2で割り切れることは同値です。

### 使用例

整数 n と `h : IsEven n` があるとき、次のように書けます。

```lean
exact (isEven_iff_two_dvd n).mp h
```

ゴール `(2 : ℤ) ∣ n` を示します。逆方向は `.mpr` です。

変数や仮定の名前は例です。実際のゴールに合わせて読み替えてください。
-/
TheoremDoc isEven_iff_two_dvd as "整数の偶数と2による整除（isEven_iff_two_dvd）"

World "ContradictionIrrationality"
Level 5
Title "偶数であることと2で割り切れることを結び付ける"

Introduction "
### 同じ条件を二通りの記号で書く
`a ∣ b` は「`a` が `b` を割り切る」と読みます。整数では、ある整数 `k` を使って `b = a * k` と書けることです。`IsEven n` も、ある整数 `k` を使って `n = 2 * k` と書けることを表します。

`IsEven n ↔ (2 : ℤ) ∣ n` の左右の定義を確かめると、同じ存在命題になっています。`rfl` は、定義に戻すと左右が同じになる場合にも使えます。なお、数学的に同値なら常に `rfl` が使えるわけではありません。
"

/-- 整数 `n` が偶数であることと、`n` が2で割り切れることが同値であると示してください。 -/
Statement isEven_iff_two_dvd (n : ℤ) : IsEven n ↔ (2 : ℤ) ∣ n := by
  Hint "両側とも `∃ k : ℤ, {n} = 2 * k` を表します。`rfl` でこの同値を示しましょう。"
  rfl

NewTactic rfl

Conclusion "同じ定義を持つ二つの書き方を結び付けました。一般に `hiff : P ↔ Q` なら、`hiff.mp` は `P → Q`、`hiff.mpr` は `Q → P` の向きの証明として使えます。この問題の同値を `isEven_iff_two_dvd` として後の問題で利用します。初めは `rw [isEven_iff_two_dvd]` によってゴールを直接書き換えても構いません。"
