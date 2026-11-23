import Game.Doc.ContrapositionParity

/-- 偶数でない整数は奇数です。 -/
TheoremDoc not_even_is_odd as "偶数でない整数は奇数"

World "ContrapositionParity"
Level 3
Title "偶数でない整数は奇数"

Introduction "
整数 `n` が偶数でないという仮定 `hn : ¬ IsEven n` から、`n` が奇数だと示します。第4回で使った `Int.even_or_odd' n` によって、`n = 2 * k` の場合と `n = 2 * k + 1` の場合に分けられます。

偶数の場合には、偶数だという証明と、偶数でないという仮定が同時にあります。この矛盾を示せば、その場合のゴールを閉じられます。Lean では `False` が矛盾を表し、`exfalso` で現在のゴールを `False` に切り替えられます。
"

/-- 整数 `n` が偶数でないという仮定から、`n` が奇数であることを示してください。 -/
Statement not_even_is_odd (n : ℤ)
    (hn : ¬ IsEven n) : IsOdd n := by
  Hint "`rcases Int.even_or_odd' n with ⟨k, hk⟩` で、整数 `k` と、偶数または奇数の形を表す仮定 `hk` を取り出しましょう。"
  rcases Int.even_or_odd' n with ⟨k, hk⟩
  Hint "`rcases {hk} with heven | hodd` で、二つの式の場合に分けましょう。"
  rcases hk with heven | hodd
  · Hint "最初は `{heven}` を使える場合です。これは偶数の形なので、仮定 `{hn}` と矛盾します。`exfalso` で、矛盾を示すゴールに切り替えましょう。"
    exfalso
    Hint "`{hn}` は `IsEven n → False` として使えます。`apply {hn}` を実行すると、`IsEven n` を示すゴールになります。"
    apply hn
    Hint "偶数の定義は、整数と、その整数を2倍すると `n` になる等式を一組にした証明です。`exact ⟨{k}, {heven}⟩` でその組を渡しましょう。"
    exact ⟨k, heven⟩
  · Hint "次は奇数の形の場合です。`exact ⟨{k}, {hodd}⟩` で、整数と、奇数の定義に必要な等式を一組にして渡しましょう。"
    exact ⟨k, hodd⟩


Conclusion "偶数の場合は仮定と矛盾し、奇数の場合は定義にあう整数と等式が得られました。"
