import Game.Doc.ProofPlanning

/--
**Leanでの定理名：** `three_dvd_cube_sub_self`

### 数学的な意味

任意の整数 n について n³−n は3の倍数です。

### 使用例

```lean
exact three_dvd_cube_sub_self n
```
-/
TheoremDoc three_dvd_cube_sub_self as "立方から元の数を引くと3の倍数（three_dvd_cube_sub_self）"

World "ComprehensiveReview"
Level 8
Title "立方から元の数を引くと3の倍数になる"

Introduction "整数 n について n³−n が3の倍数であることを示します。因数分解と整数の余りを利用できないか考えてみましょう。"

/-- 任意の整数 n に対し 3 ∣ n ^ 3 - n を示してください。 -/
Statement three_dvd_cube_sub_self (n : ℤ) : (3 : ℤ) ∣ n ^ 3 - n := by
  Hint (hidden := true) (strict := true) "n³−n を三つの連続する整数の積として表すと、3の倍数はどの因子でしょうか。"
  Hint (hidden := true) (strict := true) "第6回で確認した整数の商と余りを使います。商 n / 3 と余り0、1、2で n を表しましょう。"
  Hint (hidden := true) (strict := true) "`have hcases : ∃ j : ℤ, {n} = 3 * j ∨ {n} = 3 * j + 1 ∨ {n} = 3 * j + 2 := by use {n} / 3; omega` と書けます。"
  have hcases : ∃ j : ℤ, n = 3 * j ∨ n = 3 * j + 1 ∨ n = 3 * j + 2 := by use n / 3; omega
  Hint (hidden := true) (strict := true) "証人と三つの等式の場合を取り出しましょう。`rcases {hcases} with ⟨j, h0 | h1 | h2⟩` と書けます。"
  rcases hcases with ⟨j, h0 | h1 | h2⟩
  Hint (hidden := true) (strict := true) "余り0なら n 自身が3の倍数です。n(n²−1) の3を除いた因子は何でしょうか。"
  Hint (hidden := true) (strict := true) "`use {j} * ({n} ^ 2 - 1)` で証人を指定できます。"
  use j * (n ^ 2 - 1)
  rw [h0]
  ring
  Hint (hidden := true) (strict := true) "余り1なら n−1 が3の倍数です。n(n−1)(n+1) を使って証人を考えましょう。"
  Hint (hidden := true) (strict := true) "`use {j} * {n} * ({n} + 1)` と書けます。"
  use j * n * (n + 1)
  rw [h1]
  ring
  Hint (hidden := true) (strict := true) "余り2なら n+1 = 3(j+1) です。残りの因子を掛け合わせて証人を選びましょう。"
  Hint (hidden := true) (strict := true) "`use ({j} + 1) * {n} * ({n} - 1)` と書けます。"
  use (j + 1) * n * (n - 1)
  rw [h2]
  ring

Conclusion "三つの連続する整数 n−1、n、n+1 のうち一つは3の倍数です。どの因子が3の倍数になるかは n の余りで決まります。各場合で証人を選んで等式を証明しました。この定理を第15問で再利用します。"
