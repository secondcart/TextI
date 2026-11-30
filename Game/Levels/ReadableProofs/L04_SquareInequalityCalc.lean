import Game.Doc.ReadableProofs

-- Flat Proof: allow one-step auxiliary goals in both Statement and Runner.
set_option linter.oldObtain false

World "ReadableProofs"
Level 4
Title "等号と不等号をつないで示す"

Introduction "
### 補助的な事実から結論へ進む
第4回で扱った `(x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2)` を、途中式とその根拠が読める形で証明します。まず差の2乗が0以上であることを `sq_nonneg` で示します。この事実を `obtain hsq : 0 ≤ (x - y) ^ 2` と宣言し、次の手で `apply sq_nonneg` と書けば、何を示すために定理を使うのかが分かります。

`obtain hexpand` で、ゴールの左辺が差の2乗を引いた式に等しいことを示し、`rw [hexpand]` で左辺を書き換えます。差の2乗は0以上なので、それを引いた式は、引く前の式以下です。`A = B` と `B ≤ C` をこの順でつなぐと、ゴールの `A ≤ C` が得られます。

各タクティクを1行ずつ入力し、ゴールの変化を確認しましょう。
"

/-- 任意の実数 `x` と `y` について、途中式を使って `(x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2)` を示してください。 -/
Statement (x y : ℝ) :
    (x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by
  Hint "差の2乗が0以上であることを、`obtain` と `apply` に分けて証明しましょう。

```lean
obtain hsq : 0 ≤ (x - y) ^ 2
apply sq_nonneg
```"
  obtain hsq : 0 ≤ (x - y) ^ 2
  apply sq_nonneg
  Hint "まず `obtain` で途中の等式をゴールにし、`ring` で示します。その等式で元のゴールを書き換え、`hsq` を使って `linarith` で不等式を示します。次の操作を1行ずつ実行しましょう。

```lean
obtain hexpand : (x + y) ^ 2 = 2 * (x ^ 2 + y ^ 2) - (x - y) ^ 2
ring
rw [hexpand]
linarith
```"
  obtain hexpand : (x + y) ^ 2 = 2 * (x ^ 2 + y ^ 2) - (x - y) ^ 2
  ring
  rw [hexpand]
  linarith

Conclusion "補助事実 `hsq : 0 ≤ (x - y) ^ 2` を先に証明したことで、最後の不等式に必要な根拠が分かります。`obtain` と `ring` で等式を証明し、`rw` で左辺を書き換え、最後に `linarith` で `hsq` を使って不等式を示しました。等号と不等号を一行ずつつなぐ書き方です。"
