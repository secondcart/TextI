import Game.Doc.ContrapositionParity

/--
**Leanでの定理名：** `odd_not_even_custom`

### 数学的な意味

奇数は偶数ではありません。

### 使用例

整数 n に対しゴールが `¬ IsEven n` のとき、次のように書けます。

```lean
apply odd_not_even_custom
```

`IsOdd n` を示します。

変数や仮定の名前は例です。実際のゴールに合わせて読み替えてください。
-/
TheoremDoc odd_not_even_custom as "奇数は偶数ではない（odd_not_even_custom）"

World "ContrapositionParity"
Level 4
Title "奇数は偶数ではない"

Introduction "
ゴールは `¬ IsEven n`、つまり「`n` が偶数だと仮定すると矛盾する」です。`n` が奇数であることはすでに仮定として使えます。さらに `n` が偶数だと仮定し、二つの仮定が同時に成り立たないことを示しましょう。

奇数と偶数の定義を使うと、`n = 2 * k + 1` と `n = 2 * m` の二つの等式が得られます。これらから `2 * (m - k) = 1` が従います。整数を2倍して1にはならないので、矛盾です。
"

/-- 奇数 `n` が偶数でもあると仮定し、矛盾することを示してください。 -/
Statement odd_not_even_custom (n : ℤ)
    (hn : IsOdd n) : ¬ IsEven n := by
  Hint "`intro heven` で、`n` が偶数であると仮定しましょう。残ったゴールは `False` です。"
  intro heven
  Hint "`rcases {hn} with ⟨k, hk⟩` で、奇数の仮定から整数と等式を取り出しましょう。"
  rcases hn with ⟨k, hk⟩
  Hint "`rcases {heven} with ⟨m, hm⟩` で、偶数の仮定からも整数と等式を取り出しましょう。"
  rcases heven with ⟨m, hm⟩
  Hint "`omega` は、整数や自然数について、足し算や定数倍を含む式の等式・不等式を扱うタクティクです。`{hk}` と `{hm}` を同時に満たす整数がないことを `omega` で示しましょう。"
  omega

Conclusion "`n = 2 * k + 1` と `n = 2 * m` を同時に仮定すると、`2 * (m - k) = 1` が従います。しかし `m - k` は整数なので、左辺は偶数であり1にはなりません。第2回ですでに学んだ `omega` が、この整数についての矛盾を確認しています。"
