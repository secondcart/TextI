import Game.Topics.Multiples

/--
**Leanでの定理名：** `multiple_of_iff_dvd`

### 数学的な意味

`MultipleOf m n` と `m ∣ n` は、整数 `n` が `m` の倍数であるという同じ条件を表します。

### 使用例

整数 m, n と `h : MultipleOf m n` があるとき、次のように書けます。

```lean
exact (multiple_of_iff_dvd m n).mp h
```

ゴール `m ∣ n` を示します。逆方向は `.mpr` です。

変数や仮定の名前は例です。実際のゴールに合わせて読み替えてください。
-/
TheoremDoc multiple_of_iff_dvd as "倍数の定義と整除の記号（multiple_of_iff_dvd）"

World "LogicMultiples"
Level 11
Title "倍数の定義と割り切れることをつなぐ"

Introduction "
### 倍数と整除を同じ意味として読む
整数 `n` が `m` の倍数であることは、ある整数 `k` について `n = m * k` と書けることでした。これは「`m` が `n` を割り切る」という意味でもあります。Leanでは後者を `m ∣ n` と書き、**割る側が左、割られる側が右**です。

今回証明するのは `MultipleOf m n ↔ m ∣ n` という同値です。`constructor` で二方向に分け、それぞれで `intro h` と仮定を受け取ります。これら二つの命題は、整数について定義を展開するとLeanが同じ形として扱えるため、`exact h` で証明できます。

一般に、意味が同じ命題なら何でも `exact h` で証明できるわけではありません。ここでは**定義を展開した形が一致する**ことを利用しています。
"

/-- 整数について、`MultipleOf m n` と `m ∣ n` が同値だと示してください。 -/
Statement multiple_of_iff_dvd (m n : ℤ) : MultipleOf m n ↔ m ∣ n := by
  Hint "`constructor` で、二つの書き方が互いにもう一方を導くことを示しましょう。"
  constructor
  intro h
  Hint "`{h}` はゴールと同じ等式の存在を示しています。`exact {h}` で使えます。"
  exact h
  intro h
  Hint "逆の向きも定義を開けば同じ形です。`exact {h}` で証明できます。"
  exact h

Conclusion "
`MultipleOf m n` と `m ∣ n` が同値であることを、両方向で確認しました。`m ∣ n` は数学書でもよく使う整除記号です。`m ∣ n` は「`m` は `n` を割り切る」であり、`n ∣ m` と取り違えないようにしましょう。


整除の定義は m=0 の場合も使えます。0∣n は n=0 のとき、かつそのときに限り成立します。0で割る計算をしているわけではありません。
"
