import Game.Doc.ProofPlanning

World "ProofPlanning"
Level 7
Title "共通の因子を消すための条件を確かめる"

Introduction "
### 共通の因子が0でないことを使う
仮定 `h : a * b = a * c` から両辺の差を取り、`a * (b - c) = 0` を作ります。実数の積が0であるとき、少なくとも片方の因子が0です。そのため、`a = 0` と `b - c = 0` の二つの場合を考えます。

`ha : a ≠ 0` は、`a = 0` という場合を矛盾に導くために使います。`b - c = 0` の場合は、差が0という等式から `b = c` が従います。
"

/-- `a ≠ 0` と `a * b = a * c` から `b = c` を示してください。 -/
Statement (a b c : ℝ)
    (ha : a ≠ 0)
    (h : a * b = a * c) :
    b = c := by
  Hint "両辺の差を因数分解した式が0だと示します。`sub_eq_zero.mpr` は、二つの式が等しいという証明を、差が0だという証明に変えます。Typewriter では Ctrl+Enter で改行し、字下げした `have` 全体をまとめて入力しましょう。

```lean
have hprod : {a} * ({b} - {c}) = 0 := by
  calc
    {a} * ({b} - {c}) = {a} * {b} - {a} * {c} := by ring
    _ = 0 := sub_eq_zero.mpr {h}
```"
  have hprod : a * (b - c) = 0 := by
    calc
      a * (b - c) = a * b - a * c := by ring
      _ = 0 := sub_eq_zero.mpr h
  Hint "`rcases mul_eq_zero.mp {hprod} with hzero | hdiff` で、積のどちらの因子が0かを場合分けしましょう。"
  rcases mul_eq_zero.mp hprod with hzero | hdiff
  · Hint "`{ha} {hzero}` は、0でないという仮定に `a = 0` の証明を渡して得られる矛盾です。`exact False.elim ({ha} {hzero})` で、この場合のゴールを閉じましょう。"
    exact False.elim (ha hzero)
  · Hint "差が0であることから、`exact sub_eq_zero.mp {hdiff}` で二つの数が等しいと示しましょう。"
    exact sub_eq_zero.mp hdiff

NewTheorem sub_eq_zero
NewDefinition False.elim

Conclusion "共通の因子が0でないという仮定を使い、残った因子が0であることから等式を示しました。"
