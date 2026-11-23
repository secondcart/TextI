import Game.Doc.EquivalenceSets

World "EquivalenceSets"
Level 7
Title "三つの含意をつないで同値を示す"

Introduction "
### 矢印をたどる
`hpq : P → Q`、`hqr : Q → R`、`hrp : R → P` の三つを、`P` から `Q`、`Q` から `R`、`R` から `P` に進める矢印として読んでみましょう。例えば `Q` の証明 `hq` があるとき、`hqr hq` で `R` の証明が得られ、さらに `hrp (hqr hq)` で `P` の証明が得られます。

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
      Hint "`{Q}` から `{R}`、さらに `{P}` へと進みます。`exact {hrp} ({hqr} {hq})` と書きましょう。"
      exact hrp (hqr hq)
  · Hint "次は `{Q} ↔ {R}` です。ここでも `constructor` で二つの向きに分けましょう。"
    constructor
    · Hint "`{Q} → {R}` は `exact {hqr}` で示せます。"
      exact hqr
    · Hint "逆向きでは、`intro hr` で `{R}` の証明を受け取ります。"
      intro hr
      Hint "`{R}` から `{P}`、さらに `{Q}` へと進みます。`exact {hpq} ({hrp} {hr})` と書きましょう。"
      exact hpq (hrp hr)

Conclusion "含意を必要な順番でつなぎ、二組の命題について同値を示しました。"
