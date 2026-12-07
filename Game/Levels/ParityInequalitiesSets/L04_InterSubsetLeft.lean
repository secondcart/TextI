import Game.Doc.ParityInequalitiesSets

World "ParityInequalitiesSets"
Level 4
Title "共通部分は元の集合に含まれる"

Introduction "
### 集合・所属・包含を読む
`α : Type*` は要素の型を表す変数です。`A B : Set α` は同じ型の要素からなる二つの集合です。例えば α が整数の型なら、A と B は整数の集合です。

`x ∈ A` は x が A の元である、`S ⊆ T` は S の任意の元が T にも属する、`A ∩ B` は両方の集合に属する元全体（共通部分）という意味です。

第2回3問目では `P ∧ Q → P` を証明しました。`x ∈ A ∩ B` は `x ∈ A ∧ x ∈ B` と同じ意味なので、今回はその考え方を集合の所属に応用します。

紙では、任意の x が A ∩ B に属すると仮定します。共通部分の定義から x∈A と x∈B が分かるので、前者を示せば包含が証明できます。Lean では `intro x hx` が任意の元と所属の仮定を受け取る操作、`rcases hx with ⟨ha, hb⟩` が二つの所属の証明を取り出す操作です。
"

/-- 共通部分の要素がすべて A にも属すると示してください。 -/
Statement {α : Type*} (A B : Set α) : A ∩ B ⊆ A := by
  Hint "`intro x hx` で任意の元と共通部分への所属を受け取ります。"
  intro x hx
  Hint "共通部分への所属は連言です。`rcases {hx} with ⟨ha, hb⟩` で二つに分けましょう。"
  rcases hx with ⟨ha, hb⟩
  Hint "ゴールは A への所属です。`exact {ha}` で閉じられます。"
  exact ha

Conclusion "任意の x が共通部分に入るなら、A にも B にも入ります。A に入るという仮定だけを使って、包含の定義を満たしました。第5問では入れ子になった共通部分から三つの所属の証明を取り出し、組み直します。第6問では共通部分と和集合を組み合わせます。今回学んだ、任意の元を受け取って所属の条件を取り出す操作が、どちらの証明でも役立ちます。"
