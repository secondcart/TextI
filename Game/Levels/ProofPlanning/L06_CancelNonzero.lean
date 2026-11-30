import Game.Doc.ProofPlanning

-- Flat Proof: allow one-step auxiliary goals in both Statement and Runner.
set_option linter.oldObtain false

World "ProofPlanning"
Level 7
Title "共通の因子を消すための条件を確かめる"

Introduction "
### 共通の因子が0でないことを使う
仮定 `h : a * b = a * c` から両辺の差を取り、`a * (b - c) = 0` を作ります。実数の積が0であるとき、少なくとも片方の因子が0です。そのため、`a = 0` と `b - c = 0` の二つの場合を考えます。

`ha : a ≠ 0` は、`a = 0` という場合を矛盾に導くために使います。Lean では `a ≠ 0` は `a = 0 → False` という意味です。`a = 0` の証明を `ha` に渡すと `False` が得られます。`b - c = 0` の場合は、差が0という等式から `b = c` が従います。
"

/-- `a ≠ 0` と `a * b = a * c` から `b = c` を示してください。 -/
Statement (a b c : ℝ)
    (ha : a ≠ 0)
    (h : a * b = a * c) :
    b = c := by
  Hint (hidden := true) "両辺の差を因数分解した式が0だと示します。`sub_eq_zero.mpr` は、二つの式が等しいという証明を、差が0だという証明に変えます。各タクティクを1行ずつ入力し、ゴールの変化を確認しましょう。

```lean
obtain hprod : {a} * ({b} - {c}) = 0
obtain hexpand : {a} * ({b} - {c}) = {a} * {b} - {a} * {c}
ring
rw [hexpand]
exact sub_eq_zero.mpr {h}
```"
  obtain hprod : a * (b - c) = 0
  obtain hexpand : a * (b - c) = a * b - a * c
  ring
  rw [hexpand]
  exact sub_eq_zero.mpr h
  Hint (hidden := true) "`rcases mul_eq_zero.mp {hprod} with hzero | hdiff` で、積のどちらの因子が0かを場合分けしましょう。"
  rcases mul_eq_zero.mp hprod with hzero | hdiff
  Hint (hidden := true) "`{ha} {hzero}` は、0でないという仮定に `a = 0` の証明を渡して得られる矛盾です。`exact False.elim ({ha} {hzero})` で、この場合のゴールを閉じましょう。矛盾そのものを `obtain hfalse : False`、続いて `exact {ha} {hzero}` で取り出し、続けて `exact False.elim hfalse` と書く方法もあります。"
  exact False.elim (ha hzero)
  Hint (hidden := true) "差が0であることから、`exact sub_eq_zero.mp {hdiff}` で二つの数が等しいと示しましょう。"
  exact sub_eq_zero.mp hdiff

NewTheorem sub_eq_zero
NewDefinition False.elim

Conclusion "共通の因子が0でないという仮定を使い、残った因子が0であることから等式を示しました。

a(b−c)=0 より a=0 または b−c=0。前者は a≠0 と矛盾し、後者から b=c が従います。`False.elim` は矛盾が生じた場合のゴールを閉じるために使いました。

もし a≠0 という仮定を外したら、どちらの場合が残るでしょうか。第10問ではこの仮定を外した主張の反例を考えます。第8問の倍数の和には、この仮定が必要かどうかも比較しましょう。

`False.elim` は `False` の証明を受け取り、現在必要な命題の証明を返します。矛盾する場合に限って使えるので、根拠なしに任意の命題が真になるという意味ではありません。
"
