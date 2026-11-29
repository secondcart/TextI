import Game.Doc.ReadableProofs

/-- 偶数の和が偶数であることを、等式を順につないで示します。 -/
TheoremDoc even_add_readable as "偶数の和の途中式を示す"

World "ReadableProofs"
Level 3
Title "偶数の和の途中式を calc で書く"

Introduction "
### 式変形の根拠を一行ずつ示す
二つの仮定から、それぞれの偶数を表す整数と等式を取り出します。それらの整数を足したものを結論に使う候補として選び、和がその2倍になることを確かめます。

`calc` は、等式や不等式を順につなぐ書き方です。各行の `:= by` の後に、その行が成り立つ理由を書きます。次の行の左辺に `_` と書くと、直前の右辺と同じ式を表せます。
"

/-- 二つの偶数の和が偶数になることを、途中式の根拠が伝わる形で示してください。 -/
Statement even_add_readable (a b : ℤ)
    (ha : ∃ k : ℤ, a = 2 * k)
    (hb : ∃ l : ℤ, b = 2 * l) :
    ∃ m : ℤ, a + b = 2 * m := by
  Hint "`rcases ha with ⟨k, hk⟩` で、`a` に対応する整数 `k` と等式を取り出しましょう。"
  rcases ha with ⟨k, hk⟩
  Hint "`rcases hb with ⟨l, hl⟩` で、`b` に対応する整数 `l` と等式を取り出しましょう。"
  rcases hb with ⟨l, hl⟩
  Hint "`refine ⟨k + l, ?_⟩` で、二つの整数の和を選びます。残った `?_` では `a + b = 2 * (k + l)` を証明します。"
  refine ⟨k + l, ?_⟩
  Hint "`show a + b = 2 * (k + l)` と書くと、読者にここから示す式が伝わります。"
  show a + b = 2 * (k + l)
  Hint "最初の行は `hk` と `hl` を使って書き換え、次の行は `ring` で確かめます。Typewriter では Ctrl+Enter で改行し、`calc` の下の2行をスペース2つで字下げします。まとまり全体を書き終えたら Enter で実行しましょう。

```lean
calc
  a + b = 2 * k + 2 * l := by rw [hk, hl]
  _ = 2 * (k + l) := by ring
```"
  calc
    a + b = 2 * k + 2 * l := by rw [hk, hl]
    _ = 2 * (k + l) := by ring

NewTactic «calc» «show»

Conclusion "`k + l` を偶数の定義に必要な整数として選び、`calc` で理由を分けて書きました。最初の行の `rw [hk, hl]` は二つの偶数の表示を代入し、次の行の `ring` は `2 * k + 2 * l = 2 * (k + l)` を確かめています。**何を示すか**だけでなく、**なぜ各行が成り立つか**も読める証明です。

### 記述の確認
短い別解でも命題は証明できます。この練習ではさらに、`calc` の各行の始点と終点、代入の根拠、2をくくる計算を紙で説明できるか確認します。短い解法でクリアした場合も、模範解答を見ずに根拠付きの途中式を書き直しましょう。
"
