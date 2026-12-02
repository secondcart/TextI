import Game.Doc.ReadableProofs


World "ReadableProofs"
Level 4
Title "等号と不等号をつないで示す"

Introduction "
### 補助的な事実から結論へ進む
第4回で扱った `(x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2)` を、途中式とその根拠が読める形で証明します。まず差の2乗が0以上であることを `sq_nonneg` で示します。この事実を `have hsq : 0 ≤ (x - y) ^ 2 := by apply sq_nonneg` と書けば、何を示すために定理を使うのかが分かります。

`have hexpand : ... := by ring` で、ゴールの左辺が差の2乗を引いた式に等しいことを示し、`rw [hexpand]` で左辺を書き換えます。差の2乗は0以上なので、それを引いた式は、引く前の式以下です。`A = B` と `B ≤ C` をこの順でつなぐと、ゴールの `A ≤ C` が得られます。

各タクティクを1行ずつ入力し、ゴールの変化を確認しましょう。
"

/-- 任意の実数 `x` と `y` について、途中式を使って `(x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2)` を示してください。 -/
Statement (x y : ℝ) :
    (x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by
  Hint (strict := true) "補助命題は証明と一緒に入力します。`have hsq : 0 ≤ ({x} - {y}) ^ 2 := by apply sq_nonneg` と書きましょう。完了すると名前の付いた事実を元のゴールで利用できます。"
  have hsq : 0 ≤ (x - y) ^ 2 := by apply sq_nonneg
  Hint (strict := true) "補助命題は証明と一緒に入力します。`have hexpand : ({x} + {y}) ^ 2 = 2 * ({x} ^ 2 + {y} ^ 2) - ({x} - {y}) ^ 2 := by ring` と書きましょう。完了すると名前の付いた事実を元のゴールで利用できます。"
  have hexpand : (x + y) ^ 2 = 2 * (x ^ 2 + y ^ 2) - (x - y) ^ 2 := by ring
  Hint (hidden := true) (strict := true) "手元の等式や定理を使って書き換えましょう。`rw [{hexpand}]` と入力します。"
  rw [hexpand]
  linarith

Conclusion "補助事実 `hsq : 0 ≤ (x - y) ^ 2` を先に証明したことで、最後の不等式に必要な根拠が分かります。`have ... := by ring` で等式を証明し、`rw` で左辺を書き換え、最後に `linarith` で `hsq` を使って不等式を示しました。等号と不等号を一行ずつつなぐ書き方です。"
