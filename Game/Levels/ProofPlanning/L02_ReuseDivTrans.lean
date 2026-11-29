import Game.Doc.ProofPlanning

World "ProofPlanning"
Level 2
Title "使いたい定理の仮定と結論を照らし合わせる"

Introduction "
### 証明済みの推移性を使う
前の問題と同じ `a ∣ c` を、Mathlib の定理 `dvd_trans` で示します。定理名を Theorems で開くと、`a ∣ b` と `b ∣ c` の証明をこの順に受け取り、`a ∣ c` の証明を返すことが分かります。

このゴールには必要な二つの仮定がそろっています。定理がどの順で仮定を受け取るかを確認し、できた証明を `exact` で使いましょう。

前問では整数について `divides_transitive` を定義から証明しました。`dvd_trans` は Mathlib に用意された整除関係の推移性の定理です。今回の整数の場合には、どちらも同じ仮定から同じ結論を導く内容です。この問題では Mathlib の定理を使う練習をします。
"

/-- `dvd_trans` を使って、`a ∣ b` と `b ∣ c` から `a ∣ c` を示してください。 -/
Statement (a b c : ℤ)
    (hab : a ∣ b)
    (hbc : b ∣ c) :
    a ∣ c := by
  Hint "`dvd_trans` の一つ目の条件には `{hab}`、二つ目には `{hbc}` が対応します。`exact dvd_trans {hab} {hbc}` と入力しましょう。"
  exact dvd_trans hab hbc

NewTheorem dvd_trans

Conclusion "定理が受け取る条件と返す結論を確認し、手元の仮定を正しい順序で渡しました。

前問で証人を作って示した数学的な結果を、今回は `dvd_trans` によって再利用しました。証明済みの定理を使えば、その証明を毎回書き直す必要はありません。自分で証明した定理でも、ゲームで利用できるようになっていれば再利用できます。重要なのは、定理を使う前に必要な仮定が本当にそろっているか確かめることです。"
