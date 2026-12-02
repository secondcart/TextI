import Game.Doc.ProofPlanning
import Game.Levels.ContrapositionParity


World "ComprehensiveReview"
Level 14
Title "奇数の積について逆向きの命題を調べる"

Introduction "
### 矛盾する場合を閉じる
`exfalso` は現在のゴールを `False` に切り替えます。積が奇数なのに因子が偶数だと分かれば、その場合の仮定は矛盾しています。任意の結論を矛盾から導けるので、その枝を閉じられます。これは結論の否定を追加する `by_contra` とは異なります。

前問では、二つの整数が奇数なら積も奇数であることを示しました。その逆は「積が奇数なら二つの整数も奇数である」です。各因子の偶奇に注目し、片方が偶数なら何が起こるか考えましょう。第5回で学んだ証明を思い出し、まずは既習定理を直接呼び出さずに再構成してみましょう。
"

/-- 積が奇数ならば、二つの因子がどちらも奇数であることを示してください。 -/
Statement (a b : ℤ) : IsOdd (a * b) → IsOdd a ∧ IsOdd b := by
  Hint (hidden := true) "積が奇数だという仮定を定義に戻します。結論は連言なので、それぞれの因子の偶奇を調べましょう。"
  intro hab
  rcases hab with ⟨k, hk⟩
  constructor
  rcases Int.even_or_odd' a with ⟨m, hm | hm⟩
  Hint (hidden := true) (strict := true) "a が偶数なら積も2の倍数です。積を2と整数の積に表し、奇数という仮定と矛盾させましょう。補助命題は証明と一緒に入力します。`have he : {a} * {b} = 2 * ({m} * {b}) := by rw [{hm}]; ring` と書きましょう。完了すると名前の付いた事実を元のゴールで利用できます。"
  have he : a * b = 2 * (m * b) := by rw [hm]; ring
  Hint (hidden := true) (strict := true) "仮定から矛盾を示せばこの場合は閉じられます。`exfalso` でゴールを `False` に変えましょう。"
  exfalso
  omega
  exact ⟨m, hm⟩
  Hint (hidden := true) (strict := true) "もう一方の因子にも同じ議論が使えます。偶数の場合に矛盾を示し、奇数の場合には証人を使います。"
  rcases Int.even_or_odd' b with ⟨n, hn | hn⟩
  Hint (hidden := true) (strict := true) "次に必要な補助命題を証明します。`have he : {a} * {b} = 2 * ({a} * {n}) := by rw [{hn}]; ring` と入力しましょう。名前は自由に付けられます。"
  have he : a * b = 2 * (a * n) := by rw [hn]; ring
  exfalso
  omega
  exact ⟨n, hn⟩

NewTactic exfalso

Conclusion "
積が奇数であることから、どちらの因子も偶数ではあり得ないと分かります。前問と合わせ、両方向が成り立ちます。第5回の `odd_of_odd_mul_custom a b` を直接使う短い別解もあります。ただし、今回は偶奇による場合分けと矛盾の導き方を自分で再構成できることを目標としました。
"
