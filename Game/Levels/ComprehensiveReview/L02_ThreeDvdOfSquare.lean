import Game.Doc.ProofPlanning


/--
**Leanでの定理名：** `three_dvd_of_three_dvd_square`

### 数学的な意味

整数 `n` の平方が3の倍数なら、`n` も3の倍数です。

### 使用例

整数 n に対しゴールが `(3 : ℤ) ∣ n` のとき、次のように書けます。

```lean
apply three_dvd_of_three_dvd_square
```

`(3 : ℤ) ∣ n ^ 2` を示します。

変数や仮定の名前は例です。実際のゴールに合わせて読み替えてください。
-/
TheoremDoc three_dvd_of_three_dvd_square as "平方が3の倍数なら元の整数も3の倍数（three_dvd_of_three_dvd_square）"

World "ComprehensiveReview"
Level 2
Title "平方が3の倍数なら元の整数も3の倍数"

Introduction "
### 平方から元の整数の性質を調べる
仮定 `h : (3 : ℤ) ∣ n ^ 2` は、`n ^ 2` がある整数の3倍だという意味です。結論では、`n` 自身をある整数の3倍として表します。仮定が `n ^ 2` の情報で、結論が `n` の情報である点を確かめてから、二つをつなぐ方針を考えましょう。

第5回では、平方が2の倍数のときに元の整数も2の倍数になることを示しました。今回は割る数が3なので、第1問と同じように余りに注目する方法も考えられます。
"

/-- 整数 `n` の平方が3の倍数であるとき、`n` も3の倍数であることを示してください。 -/
Statement three_dvd_of_three_dvd_square
    (n : ℤ) (h : (3 : ℤ) ∣ n ^ 2) : (3 : ℤ) ∣ n := by
  Hint (hidden := true) "まず整除の仮定を定義に戻し、平方を3と整数の積として表しましょう。存在する整数は `rcases` で取り出せます。"
  rcases h with ⟨m, hm⟩
  Hint (hidden := true) (strict := true) "補助命題は証明と一緒に入力します。`have hc : ∃ k : ℤ, {n} = 3 * k ∨ {n} = 3 * k + 1 ∨ {n} = 3 * k + 2 := by use {n} / 3; omega` と書きましょう。完了すると名前の付いた事実を元のゴールで利用できます。"
  have hc : ∃ k : ℤ, n = 3 * k ∨ n = 3 * k + 1 ∨ n = 3 * k + 2 := by use n / 3; omega
  Hint (hidden := true) "`rcases {hc} with ⟨k, h0 | h1 | h2⟩` で余りごとに分けます。"
  rcases hc with ⟨k, h0 | h1 | h2⟩
  exact ⟨k, h0⟩
  Hint (hidden := true) (strict := true) "平方を展開し、3で割った余りが1である形に直すと、平方が3の倍数という仮定に反します。補助命題は証明と一緒に入力します。`have hr : {n} ^ 2 = 3 * (3 * {k} ^ 2 + 2 * {k}) + 1 := by rw [{h1}]; ring` と書きましょう。完了すると名前の付いた事実を元のゴールで利用できます。"
  have hr : n ^ 2 = 3 * (3 * k ^ 2 + 2 * k) + 1 := by rw [h1]; ring
  Hint (hidden := true) (strict := true) "元の数を3で割った余りが1の場合です。平方の余りと整除の仮定が矛盾しています。新しい等式 `{hr}` を使い、`omega` でこの場合を閉じましょう。"
  omega
  Hint (hidden := true) (strict := true) "元の数の余りが2でも、平方で余る数を展開から求められます。補助命題は証明と一緒に入力します。`have hr : {n} ^ 2 = 3 * (3 * {k} ^ 2 + 4 * {k} + 1) + 1 := by rw [{h2}]; ring` と書きましょう。完了すると名前の付いた事実を元のゴールで利用できます。"
  have hr : n ^ 2 = 3 * (3 * k ^ 2 + 4 * k + 1) + 1 := by rw [h2]; ring
  Hint (hidden := true) (strict := true) "元の数を3で割った余りが2の場合です。平方の余りと整除の仮定が矛盾しています。新しい等式 `{hr}` を使い、`omega` でこの場合を閉じましょう。"
  omega

Conclusion "
3で割った余りが0なら結論が得られます。余りが1または2なら平方の余りは1です。平方を3mと3l+1の両方で表せることになり、3(m−l)=1という整数では不可能な等式が生じます。`ring` は平方の展開を、`omega` は得られた整数の線形な矛盾を処理しました。対偶として、3の倍数でない整数の平方も3の倍数でないことを説明してみましょう。


整数では負の n も含みます。例えば −1=3×(−1)+2 なので、3で割った余りは2です。正の除数3に対する商と余りの取り方では、余りは常に0、1、2のいずれかです。
"
