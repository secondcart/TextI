import Game.Levels.ContrapositionParity.L08_EvenNotAlwaysMultipleOfFour

World "ContrapositionParity"
Level 12
Title "裏を調べる：2乗が4の倍数でなければ偶数でない"

Introduction "
### 第5回の総合演習：逆と裏の関係
第7問の命題 `MultipleOfFour (n ^ 2) → IsEven n` の裏は `¬ MultipleOfFour (n ^ 2) → ¬ IsEven n` です。

第8問では、元の命題の逆 `IsEven n → MultipleOfFour (n ^ 2)` を証明しました。裏は、その逆の対偶です。元の命題の対偶と混同しないようにしましょう。

今回は、第8問で証明した定理 `even_square_multiple_of_four` を利用して裏を証明します。2乗が4の倍数でないことと、元の整数が偶数であることを同時に仮定すると、どのような矛盾が得られるでしょうか。
"

/-- 2乗が4の倍数ではない整数は偶数ではないことを示してください。 -/
Statement (n : ℤ) : ¬ MultipleOfFour (n ^ 2) → ¬ IsEven n := by
  Hint (hidden := true) "`intro hfour hn` で、2乗が4の倍数でないことと、元の整数が偶数であることを仮定しましょう。"
  intro hfour hn
  Hint (hidden := true) "`{hfour}` は2乗が4の倍数ではないという仮定です。`apply {hfour}` で、2乗が4の倍数であることを示すゴールに変えましょう。"
  apply hfour
  Hint (hidden := true) "第8問の定理を Inventory で確認しましょう。`apply even_square_multiple_of_four` で、元の整数が偶数であることを示すゴールに変えられます。"
  apply even_square_multiple_of_four
  Hint (hidden := true) "ゴールは `IsEven {n}` です。仮定 `{hn}` と一致するので、`exact {hn}` で閉じましょう。"
  exact hn

Conclusion "
2乗が4の倍数でないと仮定し、さらに `n` が偶数だと仮定します。第8問の定理によれば `n ^ 2` は4の倍数になるので、最初の仮定と矛盾します。よって `n` は偶数ではありません。

第7問の元の命題を `P → Q` とすると、第8問は逆 `Q → P`、今回は裏 `¬ P → ¬ Q` です。逆からその対偶である裏を導いたことになります。

第1問で扱った『4の倍数なら偶数』は真ですが、その逆と裏は偽です。一方、第7問の命題は逆も裏も真です。元の命題が真であることだけでは逆や裏の真偽は決まりません。

今回はすでに証明した定理を利用したので、新たに倍数の計算をする必要はありませんでした。
"
