import Game.Levels.ParityInequalitiesSets
import Game.Doc.ProofPlanning


/--
**Leanでの定理名：** `six_dvd_cube_sub_self`

### 数学的な意味

どの整数 `n` についても、`n ^ 3 - n` は6の倍数です。

### 使用例

整数 n に対しゴールが `(6 : ℤ) ∣ n ^ 3 - n` のとき、次のように書けます。

```lean
exact six_dvd_cube_sub_self n
```

ゴールが閉じます。

変数や仮定の名前は例です。実際のゴールに合わせて読み替えてください。
-/
TheoremDoc six_dvd_cube_sub_self as "整数の立方から元の数を引くと6の倍数（six_dvd_cube_sub_self）"

World "ComprehensiveReview"
Level 15
Title "立方から元の数を引くと6の倍数になる"

Introduction "任意の整数 n について、差 n³−n が6の倍数であることを示します。因数分解、整除、余りによる場合分けなど、これまでの結果から使えそうなものを選びましょう。第9問の反例にも注意し、必要な根拠を一つずつ示してください。"

/-- 任意の整数 `n` について、`n ^ 3 - n` が6の倍数であることを示してください。 -/
Statement six_dvd_cube_sub_self (n : ℤ) : (6 : ℤ) ∣ n ^ 3 - n := by
  Hint (hidden := true) (strict := true) "第4回の連続する整数の積が偶数であるという定理を使いましょう。`rcases consecutive_product_even {n} with ⟨k, hk⟩` で証人を取り出せます。"
  rcases consecutive_product_even n with ⟨k, hk⟩
  Hint (hidden := true) (strict := true) "因数分解した等式を `have hfactor : {n} ^ 3 - {n} = ({n} * ({n} + 1)) * ({n} - 1) := by ring` で用意しましょう。"
  have hfactor : n ^ 3 - n = (n * (n + 1)) * (n - 1) := by ring
  Hint (hidden := true) (strict := true) "証人は `{k} * ({n} - 1)` です。`have htwo : (2 : ℤ) ∣ {n} ^ 3 - {n} := by use {k} * ({n} - 1); rw [{hfactor}]; rw [{hk}]; ring` と入力します。"
  have htwo : (2 : ℤ) ∣ n ^ 3 - n := by use k * (n - 1); rw [hfactor]; rw [hk]; ring
  Hint (hidden := true) (strict := true) "第2問と同様に、3で割った整数の商 `{n} / 3` を証人に選び、余り0、1、2の三つの場合を `omega` で示します。`have hcases : ∃ j : ℤ, {n} = 3 * j ∨ {n} = 3 * j + 1 ∨ {n} = 3 * j + 2 := by use {n} / 3; omega` と書きましょう。"
  have hcases : ∃ j : ℤ, n = 3 * j ∨ n = 3 * j + 1 ∨ n = 3 * j + 2 := by use n / 3; omega
  Hint (hidden := true) (strict := true) "まず余り0の場合の補助定理を用意します。`have hrem0 : ∀ j : ℤ, {n} = 3 * j → (3 : ℤ) ∣ {n} ^ 3 - {n} := by intro j hj; use j * ({n} ^ 2 - 1); rw [hj]; ring` と書きましょう。"
  have hrem0 : ∀ j : ℤ, n = 3 * j → (3 : ℤ) ∣ n ^ 3 - n := by intro j hj; use j * (n ^ 2 - 1); rw [hj]; ring
  Hint (hidden := true) (strict := true) "余り1の場合は n−1 が3の倍数です。`have hrem1 : ∀ j : ℤ, {n} = 3 * j + 1 → (3 : ℤ) ∣ {n} ^ 3 - {n} := by intro j hj; use j * {n} * ({n} + 1); rw [hj]; ring` と書きます。"
  have hrem1 : ∀ j : ℤ, n = 3 * j + 1 → (3 : ℤ) ∣ n ^ 3 - n := by intro j hj; use j * n * (n + 1); rw [hj]; ring
  Hint (hidden := true) (strict := true) "余り2の場合は n+1 が3の倍数です。`have hrem2 : ∀ j : ℤ, {n} = 3 * j + 2 → (3 : ℤ) ∣ {n} ^ 3 - {n} := by intro j hj; use (j + 1) * {n} * ({n} - 1); rw [hj]; ring` と書きます。"
  have hrem2 : ∀ j : ℤ, n = 3 * j + 2 → (3 : ℤ) ∣ n ^ 3 - n := by intro j hj; use (j + 1) * n * (n - 1); rw [hj]; ring
  Hint (hidden := true) (strict := true) "三つの補助定理を使って、3で割った余りがどの場合でも3の倍数と分かります。`have hthree : (3 : ℤ) ∣ {n} ^ 3 - {n} := by rcases {hcases} with ⟨j, h0 | h1 | h2⟩; exact {hrem0} j h0; exact {hrem1} j h1; exact {hrem2} j h2` と入力しましょう。"
  have hthree : (3 : ℤ) ∣ n ^ 3 - n := by rcases hcases with ⟨j, h0 | h1 | h2⟩; exact hrem0 j h0; exact hrem1 j h1; exact hrem2 j h2
  Hint (hidden := true) "3の倍数だという証明から、3を掛ける整数を取り出します。その整数が偶数か奇数かで分け、奇数の場合は元の積が偶数だという事実と両立するか確かめましょう。"
  rcases hthree with ⟨q, hq⟩
  rcases Int.even_or_odd' q with ⟨r, heven | hodd⟩
  use r
  rw [hq, heven]
  ring
  Hint (hidden := true) "q が奇数の場合を考えています。2の倍数であるという仮定 `{htwo}` から2による整除の証人を取り出し、`{hq}` と `{hodd}` を使って等式を書き換えましょう。"
  rcases htwo with ⟨s, hs⟩
  rw [hq, hodd] at hs
  Hint (hidden := true) (strict := true) "書き換えた等式 `{hs}` では、奇数と偶数が等しくなっています。これは矛盾なので、`omega` でこの場合のゴールを閉じましょう。"
  omega

Conclusion "式を因数分解して既習の結果と余りによる場合分けを使い、2の倍数であり3の倍数でもあることを示しました。

最後に n³−n=3q と書くと、左辺は偶数です。q が奇数なら3q も奇数となって矛盾するため、q=2r となる整数 r が存在します。したがって n³−n=6r であり、r が n³−n の6による整除を示す証人です。2と3が互いに素であることを使う別解もあります。
"
