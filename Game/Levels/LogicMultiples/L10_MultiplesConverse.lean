import Game.Topics.Multiples

World "LogicMultiples"
Level 10
Title "5の倍数でも10の倍数とは限らない"

Introduction "
前の問題の仮定と結論を入れ替え、「どの整数も、5の倍数なら10の倍数である」と考えます。この含意の**逆**を否定するには、5の倍数で10の倍数ではない整数を一つ挙げれば十分です。

整数に対する `m ∣ n` は「`m` が `n` を割り切る」と読みます。これは `n = m * k` を満たす整数 `k` があるという意味です。具体的な数同士なら、割り切れるかどうかを `norm_num` で計算できます。
"

/-- どの5の倍数も10の倍数であるという主張を否定してください。 -/
Statement : ¬ (∀ n : ℤ, MultipleOf 5 n → MultipleOf 10 n) := by
  Hint (hidden := true) "5の倍数をいくつか並べ、10で割ると余りが出る数を選びましょう。"
  intro h
  have h5 : MultipleOf 5 5 := by
    unfold MultipleOf
    use 1
    norm_num
  have hd : (10 : ℤ) ∣ 5 := h 5 h5
  Hint (hidden := true) "`{hd}` は10が5を割り切るという主張です。この数値の命題を計算で確かめましょう。"
  norm_num at hd

NewTactic «have»

Conclusion "5は `5 * 1` なので5の倍数です。10で割ると余りが5なので、10の倍数ではありません。この一つの整数で逆の主張を否定できました。"
