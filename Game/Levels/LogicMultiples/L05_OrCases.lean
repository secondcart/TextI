import Game.Doc

World "LogicMultiples"
Level 5
Title "場合分けしてRを示す"

Introduction "
### 共通する結論を示す
今回は `P → R` と `Q → R` を仮定して、`P ∨ Q` から `R` を示します。`P ∨ Q` が成り立つなら、`P` と `Q` の少なくとも一方が成り立ちます。それぞれの場合で `R` を得るには、どちらの規則を使えばよいでしょうか。

### タクティクを振り返る
`rcases` は、「または」の仮定を、左側が成り立つ場合と右側が成り立つ場合に分けられます。矢印の形をした証明には、その前提の証明を渡せます。たとえば `f : A → B` と `ha : A` があれば、`f ha` は `B` の証明です。
"

/-- `P` が成り立つ場合も `Q` が成り立つ場合も、結論 `R` が得られることを示してください。 -/
Statement (P Q R : Prop) : (P → R) → (Q → R) → (P ∨ Q → R) := by
  Hint "`intro hp hq hpq` で、二つの規則と『または』の仮定を受け取ります。"
  intro hp hq hpq
  Hint "`rcases {hpq} with hpp | hqq` で、`P` の場合と `Q` の場合に分けましょう。"
  rcases hpq with hpp | hqq
  · Hint "この場合は `{hpp}` が `{P}` の証明です。`exact {hp} {hpp}` で `{P}` から `{R}` を得ましょう。"
    exact hp hpp
  · Hint "この場合は `{hqq}` が `{Q}` の証明です。二つ目の規則を使い、`exact {hq} {hqq}` と書きましょう。"
    exact hq hqq

Conclusion "
### 紙に書く証明
> `P ∨ Q` を仮定する。`P` が成り立つ場合は `P → R` より `R` が成り立つ。`Q` が成り立つ場合は `Q → R` より `R` が成り立つ。したがって、どちらの場合も `R` が成り立つ。

目的は `R` を示すことです。方針は `P ∨ Q` で場合分けすることでした。各場合では、その場合に得られた仮定をちょうど前提に持つ規則を選びました。
"
