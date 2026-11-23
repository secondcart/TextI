import Game.Doc.ProofPlanning

World "ProofPlanning"
Level 2
Title "使いたい定理の仮定と結論を照らし合わせる"

Introduction "
### 証明済みの推移性を使う
前の問題と同じ `a ∣ c` を、Mathlib の定理 `dvd_trans` で示します。定理名を Theorems で開くと、`a ∣ b` と `b ∣ c` の証明をこの順に受け取り、`a ∣ c` の証明を返すことが分かります。

このゴールには必要な二つの仮定がそろっています。定理に仮定を渡し、できた証明を `exact` で使いましょう。
"

/-- `dvd_trans` を使って、`a ∣ b` と `b ∣ c` から `a ∣ c` を示してください。 -/
Statement (a b c : ℤ)
    (hab : a ∣ b)
    (hbc : b ∣ c) :
    a ∣ c := by
  Hint "`dvd_trans` の一つ目の条件には `{hab}`、二つ目には `{hbc}` が対応します。`exact dvd_trans {hab} {hbc}` と入力しましょう。"
  exact dvd_trans hab hbc

NewTheorem dvd_trans

Conclusion "定理が受け取る条件と返す結論を確認し、手元の仮定を正しい順序で渡しました。"
