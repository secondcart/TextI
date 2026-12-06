import Game.Doc.ProofPlanning

/--
**Leanでの定理名：** `square_add_self_even`

### 数学的な意味

どの整数 `n` についても、`n ^ 2 + n` は2の倍数です。

### 使用例

整数 n に対しゴールが `(2 : ℤ) ∣ n ^ 2 + n` のとき、次のように書けます。

```lean
exact square_add_self_even n
```

ゴールが閉じます。

変数や仮定の名前は例です。実際のゴールに合わせて読み替えてください。
-/
TheoremDoc square_add_self_even as "整数の平方と元の数の和は偶数（square_add_self_even）"

World "ComprehensiveReview"
Level 1
Title "平方と元の数を足すと偶数になる"

Introduction "
### 平方と元の数の和
任意の整数 `n` について、`(2 : ℤ) ∣ n ^ 2 + n` を示します。`2 ∣ t` は、ある整数 `q` を使って `t = 2 * q` と書けることを意味します。先に `n` がどんな数の場合でも、この形が作れる理由を考えてみましょう。

証明の方針が決まったら Lean で書いてみましょう。手が止まったら、ヒントを開くと、一つの方針を順に確かめられます。
"

/-- 任意の整数 `n` について、`n ^ 2 + n` が2の倍数であることを示してください。 -/
Statement square_add_self_even (n : ℤ) : (2 : ℤ) ∣ n ^ 2 + n := by
  Hint (hidden := true) (strict := true) "整数は偶数か奇数です。第4回の偶奇の場合分けを思い出し、どちらの場合も和を2と整数の積にしましょう。困ったら `Int.even_or_odd'` の型を確認して `rcases` を使います。"
  rcases Int.even_or_odd' n with ⟨k, hk⟩
  Hint (hidden := true) "`{hk}` に含まれる `∨` で場合分けします。`rcases {hk} with heven | hodd` と書きましょう。"
  rcases hk with heven | hodd
  Hint (hidden := true) "偶数の場合は `{heven}` を代入して展開し、2をくくった残りを証人にします。`use` でその整数を指定しましょう。"
  use 2 * k ^ 2 + k
  Hint (hidden := true) "選んだ整数で等式を示す段階です。`rw [{heven}]` と `ring` を使いましょう。"
  rw [heven]
  ring
  Hint (hidden := true) "奇数の場合も `{hodd}` を代入して展開し、2をくくった残りの整数を `use` で指定しましょう。"
  use 2 * k ^ 2 + 3 * k + 1
  Hint (hidden := true) "選んだ整数で等式を示す段階です。`rw [{hodd}]` と `ring` を使いましょう。"
  rw [hodd]
  ring

Conclusion "
偶数と奇数のどちらの場合も、和を2と整数の積として表せました。今回は証人となる整数を一つ指定するので、`use` で十分です。

### 既習の定理を組み合わせる別解
`n ^ 2 + n = n * (n + 1)` と因数分解すれば、第4回で証明した `consecutive_product_even` を利用できます。第6回の `isEven_iff_two_dvd` で整除を偶数性に書き換えると、次のように証明できます。

```lean
have h : n ^ 2 + n = n * (n + 1) := by ring
rw [h, ← isEven_iff_two_dvd]
exact consecutive_product_even n
```

場合分けで証人を直接作る方法も、以前に証明した定理を再利用する方法も有効です。総合演習では、問題に合う方針を自分で選びましょう。
"
