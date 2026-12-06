import Game.Doc.ProofPlanning
import Game.Levels.ContrapositionParity


World "ComprehensiveReview"
Level 14
Title "奇数の積について逆向きの命題を調べる"

Introduction "
### 矛盾する場合を閉じる
積が奇数なのに因子が偶数だと分かれば、積は偶数でもあることになり、仮定が矛盾します。このような場合は起こり得ないため、その場合のゴールを閉じることができます。今回は、積を2と整数の積に表す等式を用意し、既習の `omega` で奇数という仮定との矛盾を示します。

前問では、二つの整数が奇数なら積も奇数であることを示しました。その逆は「積が奇数なら二つの整数も奇数である」です。各因子の偶奇に注目し、片方が偶数なら何が起こるか考えましょう。第5回で学んだ証明を思い出し、まずは既習定理を直接呼び出さずに再構成してみましょう。
"

/-- 積が奇数ならば、二つの因子がどちらも奇数であることを示してください。 -/
Statement (a b : ℤ) : IsOdd (a * b) → IsOdd a ∧ IsOdd b := by
  Hint (hidden := true) "積が奇数だという仮定を定義に戻します。結論は連言なので、それぞれの因子の偶奇を調べましょう。"
  intro hab
  rcases hab with ⟨k, hk⟩
  constructor
  rcases Int.even_or_odd' a with ⟨m, hm | hm⟩
  Hint (hidden := true) (strict := true) "a が偶数なら積も2の倍数です。積を2と整数の積に表し、奇数という仮定と矛盾させましょう。`have he : {a} * {b} = 2 * ({m} * {b}) := by rw [{hm}]; ring` と書きましょう。"
  have he : a * b = 2 * (m * b) := by rw [hm]; ring
  Hint (hidden := true) (strict := true) "`{hk}` は積が奇数、`{he}` は積が偶数であることを表しています。この二つは両立しないため、今考えている場合は起こり得ません。`omega` で矛盾を示し、この場合のゴールを閉じましょう。"
  omega
  exact ⟨m, hm⟩
  Hint (hidden := true) (strict := true) "もう一方の因子にも同じ議論が使えます。偶数の場合に矛盾を示し、奇数の場合には証人を使います。"
  rcases Int.even_or_odd' b with ⟨n, hn | hn⟩
  Hint (hidden := true) (strict := true) "次に必要な補助命題を証明します。`have he : {a} * {b} = 2 * ({a} * {n}) := by rw [{hn}]; ring` と入力しましょう。名前は自由に付けられます。"
  have he : a * b = 2 * (a * n) := by rw [hn]; ring
  Hint (hidden := true) (strict := true) "こちらも、積が奇数であるという `{hk}` と偶数であるという `{he}` が矛盾します。先ほどと同じように `omega` でこの場合を閉じましょう。"
  omega
  exact ⟨n, hn⟩

NewTactic exfalso

Conclusion "
積が奇数であることから、どちらの因子も偶数ではあり得ないと分かります。前問と合わせ、両方向が成り立ちます。第5回の `odd_of_odd_mul_custom a b` を直接使う短い別解もあります。ただし、今回は偶奇による場合分けと矛盾の導き方を自分で再構成できることを目標としました。

### 発展：矛盾を明示する別解
仮定が矛盾していれば、どのような結論でも導けます。`exfalso` はこの論理規則を使って、現在のゴールを `False` に切り替えるタクティクです。`by_contra` と異なり、結論の否定を新しい仮定として追加するわけではありません。

今回の偶数の場合では、積が偶数であるという補助命題を用意した後、`omega` の代わりに `exfalso`、`omega` の順に入力する別解もあります。`omega` だけで矛盾を処理する方法を模範解答とし、このタクティクの使用は任意です。
"
