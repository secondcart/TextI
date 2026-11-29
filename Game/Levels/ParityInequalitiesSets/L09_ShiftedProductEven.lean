import Game.Doc.ParityInequalitiesSets

World "ParityInequalitiesSets"
Level 10
Title "3離れた二つの整数の積は偶数"

Introduction "
### 積に現れる二つの整数を調べる
`n * (n + 3)` は、整数 `n` と、それより3大きい整数の積です。第1回では、掛ける二つの整数のうち片方が偶数なら、その積は偶数になると示しました。

第3問では、`n` と `n + 1` の積を調べるために、`n` が偶数の場合と奇数の場合に分けました。今回は、`n` に3を足したときに偶奇がどう変わるかを、二つの場合それぞれで考えましょう。
"

/-- 任意の整数 `n` について、`n * (n + 3)` が偶数であることを示してください。 -/
Statement (n : ℤ) : IsEven (n * (n + 3)) := by
  rcases Int.even_or_odd' n with ⟨k, hk⟩
  rcases hk with heven | hodd
  Hint (hidden := true) "まず偶数の場合です。仮定 `{heven}` を使うと、積を作る二つの整数のうち、どちらをそのまま2倍の形で書けるでしょうか。"
  · unfold IsEven
    Hint (hidden := true) "仮定 `{heven}` の形を積の二つの因数に当てはめてみましょう。片方から2を取り出すと、2に何を掛ける形になりますか。"
    use k * (2 * k + 3)
    rw [heven]
    ring
  · unfold IsEven
    Hint (hidden := true) "仮定 `{hodd}` を使うと、`n + 3` をどう表せるでしょうか。まず `n + 3` を2倍の形に整理し、その形から積が偶数になる理由を考えましょう。"
    use (2 * k + 1) * (k + 2)
    rw [hodd]
    ring

Conclusion "`n` の偶奇に応じて、積のどちらの因数から2を取り出せるかを確かめられました。"
