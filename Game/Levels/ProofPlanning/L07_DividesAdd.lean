import Game.Doc.ProofPlanning

World "ProofPlanning"
Level 8
Title "同じ整数の倍数を足す"

Introduction "
### 倍数の和
`a ∣ b` と `a ∣ c` は、`b` と `c` がそれぞれ `a` の整数倍であるという仮定です。結論の `a ∣ b + c` を示すには、和 `b + c` がある整数の `a` 倍になることを確かめます。

使える仮定と示すべき結論を書き出し、それぞれを定義に戻しましょう。最後に必要な整数と等式が見えたら、仮定からどう組み立てるか考えてみましょう。
"

/-- 整数 `a` が `b` と `c` を割り切るとき、和 `b + c` も割り切ることを示してください。 -/
Statement (a b c : ℤ)
    (hab : a ∣ b) (hac : a ∣ c) :
    a ∣ b + c := by
  Hint (hidden := true) "二つの仮定から、`{b}` と `{c}` を `{a}` 倍の形に書くための整数をそれぞれ取り出しましょう。"
  rcases hab with ⟨k, hk⟩
  rcases hac with ⟨l, hl⟩
  Hint (hidden := true) "`{hk}` と `{hl}` で和を書き換えると、両方の項に `{a}` が掛かっています。共通の因子をくくったとき、どんな整数が残るでしょうか。"
  refine ⟨k + l, ?_⟩
  calc
    b + c = a * k + a * l := by rw [hk, hl]
    _ = a * (k + l) := by ring

Conclusion "仮定から得た二つの等式を使って、和を `a` の整数倍として表せました。"
