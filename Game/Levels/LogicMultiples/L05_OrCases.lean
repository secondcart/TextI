import Game.Doc

World "LogicMultiples"
Level 5
Title "場合分けしてRを示す"

Introduction "
### 「または」の仮定を場合分けして使う
`P ∨ Q` を証明するときは、どちらか一方を示せば十分でした。しかし、**`P ∨ Q` が仮定として与えられたとき**には、どちらが成り立つかはまだ分かりません。したがって、`P` の場合と `Q` の場合の両方を考えます。

今回は `P → R`、`Q → R`、`P ∨ Q` から `R` を示します。`P` なら `P → R` を、`Q` なら `Q → R` を使えます。Leanでは `rcases hpq with hpp | hqq` が場合分けに対応します。

`f : A → B` と `ha : A` があるとき、`f ha` は `B` の証明です。これは数学で「`A` と `A → B` から `B` を結論する」ことに当たります。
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
> `P ∨ Q` を仮定する。`P` が成り立つ場合は `P → R` より `R` が成り立つ。`Q` が成り立つ場合は `Q → R` より `R` が成り立つ。よって、どちらの場合も `R` が成り立つ。

Leanでは `rcases` が場合分け、`hp hpp` と `hq hqq` が各場合での含意の適用に対応します。「選言を証明する」と「選言の仮定を使う」は別の操作だと確認しましょう。
"
