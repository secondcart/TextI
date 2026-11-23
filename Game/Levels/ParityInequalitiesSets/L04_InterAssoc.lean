import Game.Doc.ParityInequalitiesSets

World "ParityInequalitiesSets"
Level 4
Title "共通部分の括弧を移す"

Introduction "
### 集合と部分集合
`A : Set α` は、`A` が `α` 型の要素を集めた集合であることを表します。たとえば整数の集合なら `α` は `ℤ` です。`α : Type*` と書くと、その型を任意に選べます。ここでは `A`、`B`、`C` の要素はすべて同じ型です。`x ∈ A` は「`x` は集合 `A` に入っている」と読みます。

`S ⊆ T` は「`S` に入っているものはすべて `T` にも入っている」という意味です。`intro x hx` で、任意の要素 `x` と、`x` が左側の集合に入っているという仮定 `hx` を受け取れます。ゴールは `x` が右側の集合にも入ることです。

### 共通部分と「かつ」
`A ∩ B` は `A` と `B` の共通部分です。`x ∈ A ∩ B` を示すには、`x ∈ A` と `x ∈ B` の両方を示します。第2回の「かつ」と同じように、`rcases` で仮定を分けたり、`constructor` でゴールを分けたりできます。
"

/-- `A ∩ (B ∩ C)` の要素が、すべて `(A ∩ B) ∩ C` にも入ることを示してください。 -/
Statement {α : Type*} (A B C : Set α) :
    A ∩ (B ∩ C) ⊆ (A ∩ B) ∩ C := by
  intro x hx
  Hint "仮定 `{hx}` から、`{x}` が `{A}`、`{B}`、`{C}` にそれぞれ入っていることを取り出しましょう。`rcases {hx} with ⟨ha, hb, hc⟩` は、二重になった『かつ』をまとめて分けます。"
  rcases hx with ⟨ha, hb, hc⟩
  Hint "今度は右側の括弧に沿って証明を組み立てます。`constructor` で、`{x} ∈ {A} ∩ {B}` と `{x} ∈ {C}` の二つに分けましょう。"
  constructor
  · Hint "最初のゴールも共通部分です。もう一度 `constructor` で、`{A}` に入ることと `{B}` に入ることに分けましょう。"
    constructor
    · Hint "`{A}` に入ることは仮定 `{ha}` が示しています。`exact {ha}` で使いましょう。"
      exact ha
    · Hint "`{B}` に入ることを `exact {hb}` で示しましょう。"
      exact hb
  · Hint "最後に `{C}` に入ることを `exact {hc}` で示しましょう。"
    exact hc

Conclusion "三つの集合に入っているという仮定を取り出し、右側の括弧に沿って組み合わせました。"
