import Game.Doc.ProofPlanning

World "ComprehensiveReview"
Level 7
Title "一方の項と和から残る項の整除性を示す"

Introduction "
整数 `a` が `b` と `b + c` を割り切るとき、残る項 `c` を `a` の整数倍として書きます。二つの仮定からどんな等式を取り出せるか考えましょう。
"

/-- `a` が `b` と `b + c` を割り切るとき、`a` が `c` を割り切ることを示してください。 -/
Statement (a b c : ℤ) (hb : a ∣ b) (hsum : a ∣ b + c) : a ∣ c := by
  Hint (hidden := true) "和から一方の項を引くと、残る項が得られます。二つの仮定で得られる整数をどのように組み合わせればよいでしょうか。"
  rcases hb with ⟨k, hk⟩
  rcases hsum with ⟨l, hl⟩
  refine ⟨l - k, ?_⟩
  calc
    c = (b + c) - b := by ring
    _ = a * l - a * k := by rw [hl, hk]
    _ = a * (l - k) := by ring

Conclusion "
a の整数倍どうしの差は a の整数倍です。二つの仮定を定義に戻し、差を取ると必要な整数が見つかります。a が0の場合も含まれます。このとき仮定は b=0 と b+c=0 を意味し、c=0 となります。a≠0 を追加する必要はありません。
"
