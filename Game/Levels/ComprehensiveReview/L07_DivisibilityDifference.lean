import Game.Doc.ProofPlanning


World "ComprehensiveReview"
Level 7
Title "一方の項と和から残る項の整除性を示す"

Introduction "
整数 `a` が `b` と `b + c` を割り切るとき、残る項 `c` を `a` の整数倍として書きます。二つの仮定からどんな等式を取り出せるか考えましょう。
"

/-- `a` が `b` と `b + c` を割り切るとき、`a` が `c` を割り切ることを示してください。 -/
Statement (a b c : ℤ) (hb : a ∣ b) (hsum : a ∣ b + c) : a ∣ c := by
  Hint (hidden := true) (strict := true) "和から一方の項を引くと、残る項が得られます。二つの仮定で得られる整数をどのように組み合わせればよいでしょうか。"
  rcases hb with ⟨k, hk⟩
  rcases hsum with ⟨l, hl⟩
  Hint (hidden := true) (strict := true) "和の証人 `{l}` から一方の項の証人 `{k}` を引きます。`use {l} - {k}` で整数を指定しましょう。"
  use l - k
  Hint (hidden := true) (strict := true) "c を既に整除性が分かっている二つの式で表せますか。"
  Hint (hidden := true) (strict := true) "`have hdifference : {c} = ({b} + {c}) - {b} := by ring` と入力しましょう。"
  have hdifference : c = (b + c) - b := by ring
  Hint (hidden := true) (strict := true) "手元の等式や定理を使って書き換えましょう。`rw [{hdifference}]` と入力します。"
  rw [hdifference]
  rw [hl, hk]
  ring

Conclusion "
a の整数倍どうしの差は a の整数倍です。二つの仮定を定義に戻し、差を取ると必要な整数が見つかります。a が0の場合も含まれます。このとき仮定は b=0 と b+c=0 を意味し、c=0 となります。a≠0 を追加する必要はありません。
"
