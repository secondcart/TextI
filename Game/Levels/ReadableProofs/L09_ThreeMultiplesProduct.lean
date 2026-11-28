import Game.Doc.ReadableProofs

World "ReadableProofs"
Level 9
Title "3の倍数を三つ掛ける"

Introduction "
### 発展練習　積を27の倍数として表す
`a`、`b`、`c` はいずれも整数で、3の倍数です。それぞれの仮定に現れる整数と等式に名前を付け、三つの数の積が27の倍数であることを示しましょう。

第5問の証明を振り返り、整数を選ぶ段階と、その整数を使って等式を示す段階を分けてみましょう。`calc` を使うと、仮定で書き換えるところと積を整理するところを一段ずつ追えます。
"

/-- 3の倍数である三つの整数の積を、整数の27倍として表してください。 -/
Statement (a b c : ℤ)
    (ha : ∃ k : ℤ, a = 3 * k)
    (hb : ∃ l : ℤ, b = 3 * l)
    (hc : ∃ r : ℤ, c = 3 * r) :
    ∃ m : ℤ, (a * b) * c = 27 * m := by
  Hint (hidden := true) "三つの仮定の等式を積に代入した形を考えましょう。どの因子から3を一つずつ取り出せるでしょうか。"
  rcases ha with ⟨k, hk⟩
  rcases hb with ⟨l, hl⟩
  rcases hc with ⟨r, hr⟩
  Hint (hidden := true) "三つの3をまとめたとき、積に残る整数の部分は何でしょうか。選んだ整数と27との積が、元の積と等しいことを示しましょう。"
  refine ⟨(k * l * r : ℤ), ?_⟩
  calc
    (a * b) * c = ((3 * k) * (3 * l)) * (3 * r) := by rw [hk, hl, hr]
    _ = 27 * (k * l * r) := by ring

Conclusion "三つの仮定から得た整数 `k`、`l`、`r` を区別し、`k * l * r` を証人として選びました。`calc` では `rw [hk, hl, hr]` で積を三つの3の倍数に置き換え、`ring` で `3 * 3 * 3 = 27` を整理しています。第5問と同じ構成を、因子が三つの場合にも応用できました。"
