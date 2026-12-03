import Game.Doc.ProofPlanning
import Game.Mathlib.ContradictionIrrationality


/--
**Leanでの定理名：** `five_dvd_of_square_nat`

### 数学的な意味

自然数の平方が5で割り切れるなら、もとの数も5で割り切れます。

### 使用例

自然数 n に対しゴールが `5 ∣ n` のとき、次のように書けます。

```lean
apply five_dvd_of_square_nat
```

`5 ∣ n ^ 2` を示します。

変数や仮定の名前は例です。実際のゴールに合わせて読み替えてください。
-/
TheoremDoc five_dvd_of_square_nat as "平方が5の倍数なら元の自然数も5の倍数（five_dvd_of_square_nat）"

World "ComprehensiveReview"
Level 10
Title "5で割った余りから平方の性質を調べる"

Introduction "
`n % 5` は、自然数 `n` を5で割った余りです。もとの数の余りと、平方の余りを比べます。これを使って、平方が5の倍数になるのはどの場合か考えましょう。

第2問と同じく、商を k、余りを r として n=5k+r と表します。平方を展開すると n²=25k²+10kr+r² となるため、平方の余りは r² の余りと一致します。r が0, 1, 2, 3, 4 のとき、平方の余りは順に0, 1, 4, 4, 1です。余りが0でない場合に、平方が5の倍数という仮定とどう矛盾するか考えましょう。
"

/-- 自然数 `n` の平方が5で割り切れるとき、`n` も5で割り切れることを示してください。 -/
Statement five_dvd_of_square_nat (n : ℕ) (h : 5 ∣ n ^ 2) : 5 ∣ n := by
  Hint (hidden := true) "第2問を思い出しましょう。まず平方が5倍になることを表す整数（ここでは自然数）を取り出します。"
  rcases h with ⟨m, hm⟩
  Hint (hidden := true) (strict := true) "商 n / 5 を証人に選び、余り0から4の五つの形を `omega` で示せます。補助命題は証明と一緒に入力します。`have hc : ∃ k : ℕ, {n} = 5 * k ∨ {n} = 5 * k + 1 ∨ {n} = 5 * k + 2 ∨ {n} = 5 * k + 3 ∨ {n} = 5 * k + 4 := by use {n} / 5; omega` と書きましょう。完了すると名前の付いた事実を元のゴールで利用できます。"
  have hc : ∃ k : ℕ, n = 5 * k ∨ n = 5 * k + 1 ∨ n = 5 * k + 2 ∨ n = 5 * k + 3 ∨ n = 5 * k + 4 := by use n / 5; omega
  Hint (hidden := true) (strict := true) "仮定や定理から必要な情報を取り出します。例えば `rcases {hc} with ⟨k, h0 | h1 | h2 | h3 | h4⟩` と入力しましょう。新しく付ける名前は自由です。"
  rcases hc with ⟨k, h0 | h1 | h2 | h3 | h4⟩
  exact ⟨k, h0⟩
  Hint (hidden := true) (strict := true) "余り1の場合は平方を5倍の式に1を足した形にします。`rw` と `ring` で等式を作り、`omega` で矛盾を示しましょう。補助命題は証明と一緒に入力します。`have hr : {n} ^ 2 = 5 * (5 * {k} ^ 2 + 2 * {k}) + 1 := by rw [{h1}]; ring` と書きましょう。完了すると名前の付いた事実を元のゴールで利用できます。"
  have hr : n ^ 2 = 5 * (5 * k ^ 2 + 2 * k) + 1 := by rw [h1]; ring
  Hint (hidden := true) (strict := true) "元の数を5で割った余りが1の場合です。平方の余りと整除の仮定が矛盾しています。新しい等式 `{hr}` を使い、`omega` でこの場合を閉じましょう。"
  omega
  Hint (hidden := true) (strict := true) "次に必要な補助命題を証明します。`have hr : {n} ^ 2 = 5 * (5 * {k} ^ 2 + 4 * {k}) + 4 := by rw [{h2}]; ring` と入力しましょう。名前は自由に付けられます。"
  have hr : n ^ 2 = 5 * (5 * k ^ 2 + 4 * k) + 4 := by rw [h2]; ring
  Hint (hidden := true) (strict := true) "元の数を5で割った余りが2の場合です。平方の余りと整除の仮定が矛盾しています。新しい等式 `{hr}` を使い、`omega` でこの場合を閉じましょう。"
  omega
  Hint (hidden := true) (strict := true) "次に必要な補助命題を証明します。`have hr : {n} ^ 2 = 5 * (5 * {k} ^ 2 + 6 * {k} + 1) + 4 := by rw [{h3}]; ring` と入力しましょう。名前は自由に付けられます。"
  have hr : n ^ 2 = 5 * (5 * k ^ 2 + 6 * k + 1) + 4 := by rw [h3]; ring
  Hint (hidden := true) (strict := true) "元の数を5で割った余りが3の場合です。平方の余りと整除の仮定が矛盾しています。新しい等式 `{hr}` を使い、`omega` でこの場合を閉じましょう。"
  omega
  Hint (hidden := true) (strict := true) "次に必要な補助命題を証明します。`have hr : {n} ^ 2 = 5 * (5 * {k} ^ 2 + 8 * {k} + 3) + 1 := by rw [{h4}]; ring` と入力しましょう。名前は自由に付けられます。"
  have hr : n ^ 2 = 5 * (5 * k ^ 2 + 8 * k + 3) + 1 := by rw [h4]; ring
  Hint (hidden := true) (strict := true) "元の数を5で割った余りが4の場合です。平方の余りと整除の仮定が矛盾しています。新しい等式 `{hr}` を使い、`omega` でこの場合を閉じましょう。"
  omega

Conclusion "
平方の余りが0になるのは、元の数の余りが0の場合だけです。余り1〜4の場合は平方を5倍の自然数に1または4を足した形に直し、仮定との矛盾を `omega` で示しました。第2問と同じ証明方針で、割る数が変わっても使える考え方です。この性質を次問で二つの数に適用します。


紙の確認：余り0、1、2、3、4を横に並べて、それぞれの平方を5で割った余りを記入しましょう。5通りで漏れがない理由と、余りが0になる場合を説明してください。
"
