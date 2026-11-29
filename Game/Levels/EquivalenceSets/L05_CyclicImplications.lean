import Game.Doc.EquivalenceSets

World "EquivalenceSets"
Level 8
Title "三つの含意をつないで同値を示す"

Introduction "
### 矢印をたどる
`hpq : P → Q`、`hqr : Q → R`、`hrp : R → P` の三つを、`P` から `Q`、`Q` から `R`、`R` から `P` に進める矢印として読んでみましょう。証明したい結論から逆向きに考えるには `apply` が便利です。例えば `Q` を仮定して `P` を示したいなら、`P` を示すために `R` が必要で、その `R` には `Q` が必要だとたどれます。

ゴールの `∧` は、`P ↔ Q` と `Q ↔ R` の両方を求めています。それぞれの同値で必要な二方向を、手元の矢印でどうつなげるか考えましょう。
"

/-- 三つの含意を使って、`P ↔ Q` と `Q ↔ R` の両方を示してください。 -/
Statement (P Q R : Prop)
    (hpq : P → Q)
    (hqr : Q → R)
    (hrp : R → P) :
    (P ↔ Q) ∧ (Q ↔ R) := by
  Hint "`constructor` で、二つの同値をそれぞれ示すゴールに分けましょう。"
  constructor
  · Hint "まず `{P} ↔ {Q}` です。`constructor` で二つの向きに分けましょう。"
    constructor
    · Hint "`{P} → {Q}` はそのまま `exact {hpq}` で示せます。"
      exact hpq
    · Hint "逆向きでは、`intro hq` で `{Q}` の証明を受け取ります。"
      intro hq
      Hint "ゴール `{P}` を示すために、まず `{R} → {P}` の仮定 `hrp` を `apply` しましょう。"
      apply hrp
      Hint "新しいゴールは `{R}` です。`Q → R` の仮定 `hqr` を使いましょう。"
      apply hqr
      Hint "残ったゴール `{Q}` は仮定 `hq` で示せます。"
      exact hq
  · Hint "次は `{Q} ↔ {R}` です。ここでも `constructor` で二つの向きに分けましょう。"
    constructor
    · Hint "`{Q} → {R}` は `exact {hqr}` で示せます。"
      exact hqr
    · Hint "逆向きでは、`intro hr` で `{R}` の証明を受け取ります。"
      intro hr
      Hint "`{Q}` を示すには `P → Q` の仮定 `hpq` を使います。"
      apply hpq
      Hint "新しいゴール `{P}` に対して `R → P` の仮定 `hrp` を使いましょう。"
      apply hrp
      Hint "残ったゴール `{R}` は仮定 `hr` で示せます。"
      exact hr

Conclusion "含意を必要な順番でつなぎ、二組の命題について同値を示しました。`apply` は、目標の結論を示すために何が必要かを逆向きにたどる操作です。例えば `P` を示すために `apply hrp`、続けて `apply hqr` とすると、ゴールは `P` → `R` → `Q` と変わり、最後に `exact hq` で閉じられます。"
