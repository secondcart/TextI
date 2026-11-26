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
  Hint "`{h}` の結論は `False` です。`apply {h}` によって、残るゴールを `¬ {P}` に変えましょう。"
  apply h
  Hint "`{hn} : ¬ {P}` はまさに必要な仮定です。`exact {hn}` で証明を終えます。"
  exact hn

NewTactic classical

Conclusion "
### 紙の証明
> `P` が成り立たないと仮定すると、`¬ P` が成り立つ。これは仮定 `¬¬P` と矛盾する。よって排中律により `P` が成り立つ。

`by_contra hn` が、否定を仮定して矛盾を示す段階への切り替えに当たります。`apply h` で「矛盾を得るには `¬ P` を示せばよい」とゴールを戻し、`exact hn` で終えます。`by_contra` 自体が古典論理を利用するため、この証明では `classical` と入力する必要はありません。
"
