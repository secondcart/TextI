import Game.Doc.ContradictionIrrationality

World "ContradictionIrrationality"
Level 1
Title "二重否定からもとの命題を示す"

Introduction "
### 何を仮定して矛盾を導くか
`¬ P` を示すときは、`P` を仮定して矛盾 `False` を示します。Lean では `¬ P` は `P → False` なので、`intro h` から始められます。

**背理法**では、`P` を示すために `¬ P` を仮定します。「`P` または `¬ P` のどちらかが成り立つ」という原理を**排中律**と呼びます。`¬ P` から矛盾が出れば、排中律の二つの場合のうち `P` が成り立ちます。この教材は、排中律を認める古典論理を用います。

今回は `h : ¬¬P` が与えられています。`¬¬P` は `¬ (¬ P)` と同じなので、`h` に `¬ P` の証明を渡せば `False` が得られます。`by_contra` で `¬ P` を仮定するところから始めましょう。
"

/-- `¬¬P` が成り立つという仮定から、`P` が成り立つことを示してください。 -/
Statement (P : Prop) (h : ¬¬P) : P := by
  Hint "`by_contra hn` と入力しましょう。`hn : ¬ {P}` が仮定に加わり、ゴールが `False` に変わります。"
  by_contra hn
  Hint "`{h}` は `¬ {P} → False` として使えます。そこへ `{hn}` を渡し、`exact {h} {hn}` で矛盾を示しましょう。"
  exact h hn

NewTactic classical

Conclusion "
### 紙の証明
> `P` が成り立たないと仮定すると、`¬ P` が成り立つ。これは仮定 `¬¬P` と矛盾する。よって排中律により `P` が成り立つ。

`by_contra hn` が、否定を仮定して矛盾を示す段階への切り替えに当たります。`exact h hn` が、もとの仮定から矛盾を導く一行に当たります。
"
