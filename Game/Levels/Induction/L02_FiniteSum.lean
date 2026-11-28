import Game.Doc.Induction

open scoped BigOperators

World "Induction"
Level 2
Title "有限和で0から4までを足す"

Introduction "
### `∑` と `Finset.range` を読む
`Finset.range 5` は、0以上5未満の自然数を集めた有限集合 `{0, 1, 2, 3, 4}` です。`∑ i ∈ Finset.range 5, i` は、この集合から `i` の値を一つずつ取り、コンマの後ろにある式 `i` を足し合わせるという意味です。

今回は `0 + 1 + 2 + 3 + 4 = 10` になることを示します。Lean の入力欄では `\\sum` を入力して Tab を押すと `∑` になります。

### 計算前に予想する
`Finset.range 5` に含まれる最後の自然数は何でしょうか。最初の項、最後の項、項数を紙に書いてから計算しましょう。
"

/-- `Finset.range 5` のすべての要素を足すと `10` になることを示してください。 -/
Statement : (∑ i ∈ Finset.range 5, i) = 10 := by
  Hint "この和は、決まった5個の自然数を足す計算です。`norm_num` で値を確かめましょう。"
  norm_num

NewDefinition Finset.range

Conclusion "`Finset.range 5` が `0, 1, 2, 3, 4` を表し、`∑` でそれらを足すと10になると確認できました。次の問題では、この有限和を帰納法で扱います。

### 答え合わせ
`Finset.range 5` は0,1,2,3,4の5項です。5は含まれません。和は10になります。
"
