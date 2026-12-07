import Game.Doc.EquivalenceSets

World "ExistenceUniqueness"
Level 10
Title "二つの成分を指定した組はただ一つ"

Introduction "実数の順序対の型は `ℝ × ℝ` です。`(a, b)` は第1成分 a、第2成分 b の組です。組 p の第1成分は `p.1`、第2成分は `p.2` と書きます。`rcases p with ⟨x, y⟩` で組を二つの成分に分解できます。これは連言の分解と似ていますが、命題の証明ではなく二つの実数を取り出す操作です。存在では組を選び、一意性では任意の組を分解して成分が一致することを示しましょう。"

/-- 成分が a と b である実数の組がただ一つ存在すると示してください。 -/
Statement (a b : ℝ) : ∃! p : ℝ × ℝ, p.1 = a ∧ p.2 = b := by
  Hint "候補は `(a, b)` です。`refine ⟨({a}, {b}), ?_, ?_⟩` で存在性と一意性に分けます。"
  refine ⟨(a, b), ?_, ?_⟩
  Hint "成分ごとの等式を証明します。`constructor` の後、同じ値の等式は `rfl` で証明できます。"
  constructor
  rfl
  rfl
  Hint "条件を満たす任意の組とその条件を受け取ります。`intro p hp` と書きましょう。"
  intro p hp
  Hint "`rcases {p} with ⟨x, y⟩` で組の成分を取り出します。"
  rcases p with ⟨x, y⟩
  Hint "`rcases {hp} with ⟨hx, hy⟩` で二つの成分の等式を取り出しましょう。"
  rcases hp with ⟨hx, hy⟩
  Hint (strict := true) "組の第1成分が x であることを使って等式を用意します。`have h1 : {x} = {a} := by exact {hx}` と書けます。"
  have h1 : x = a := by exact hx
  Hint (strict := true) "第2成分も同じです。`have h2 : {y} = {b} := by exact {hy}` と書けます。"
  have h2 : y = b := by exact hy
  Hint "二つの成分の等式で組を書き換えます。`rw [{h1}, {h2}]` と書けます。"
  rw [h1, h2]

Conclusion "候補 (a,b) は両成分の条件を満たします。任意の解 (x,y) は x=a、y=b を満たすため候補と等しくなります。組を一つの対象として扱うことと、その成分を使って証明することを学びました。第12回では連立一次方程式の解の組に応用します。"
