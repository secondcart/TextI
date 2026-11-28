import Game.Doc.ReadableProofs

World "ReadableProofs"
Level 4
Title "等号と不等号をつないで示す"

Introduction "
### 補助的な事実から結論へ進む
第4回で扱った `(x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2)` を、途中式とその根拠が読める形で証明します。まず差の2乗が0以上であることを `sq_nonneg` で示します。この事実を `have hsq : 0 ≤ (x - y) ^ 2 := by` と宣言し、その中で `apply sq_nonneg` と書けば、何を示すために定理を使うのかが分かります。

`calc` の最初の行では、ゴールの左辺を、差の2乗を引いた形に書き直します。次の行の `_` は直前の右辺を表します。差の2乗は0以上なので、それを引いた式は、引く前の式以下です。`A = B` と `B ≤ C` をこの順でつなぐと、ゴールの `A ≤ C` が得られます。

Typewriter では、Ctrl+Enter で改行しながら `calc` 全体を一つの入力欄に書き、最後に Enter で実行します。`calc` に続く式の各行をそろえて字下げし、各行の `by` に続く証明をさらに字下げします。
"

/-- 任意の実数 `x` と `y` について、途中式を使って `(x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2)` を示してください。 -/
Statement (x y : ℝ) :
    (x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by
  Hint "差の2乗が0以上であることを、`have` と `apply` に分けて証明しましょう。

```lean
have hsq : 0 ≤ (x - y) ^ 2 := by
  apply sq_nonneg
```"
  have hsq : 0 ≤ (x - y) ^ 2 := by
    apply sq_nonneg
  Hint "1行目は `ring` で式を書き直し、2行目は `hsq` を使って `linarith` で不等式を示します。次の `calc` 全体をまとめて入力しましょう。

```lean
calc
  (x + y) ^ 2 =
      2 * (x ^ 2 + y ^ 2) - (x - y) ^ 2 := by
        ring
  _ ≤ 2 * (x ^ 2 + y ^ 2) := by
        linarith
```"
  calc
    (x + y) ^ 2 =
        2 * (x ^ 2 + y ^ 2) - (x - y) ^ 2 := by
          ring
    _ ≤ 2 * (x ^ 2 + y ^ 2) := by
          linarith

Conclusion "補助事実 `hsq : 0 ≤ (x - y) ^ 2` を先に証明したことで、最後の不等式に必要な根拠が分かります。`calc` では、まず `ring` で等しい式に書き換え、次に `linarith` で `hsq` を使って不等式を示しました。等号と不等号を一行ずつつなぐ書き方です。"
