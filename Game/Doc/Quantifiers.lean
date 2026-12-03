import Game.Doc
import Game.Mathlib.Quantifiers

/-- `positivity` は、式が正であることや、0以上であることを示します。例えば、実数の2乗は0以上です。 -/
TacticDoc positivity

/-- `linarith` は、等式や不等式の両辺を定数倍して足し合わせ、結論を示します。不等式を掛けるのは正の数です。2乗や積を一つの量として扱い、新たな積の不等式は作りません。矛盾する式がそろえば `False` も示せます。 -/
TacticDoc linarith

/--
**Leanでの定理名：** `sq_nonneg`

### 数学的な意味

実数の2乗は0以上です。`sq_nonneg t` は、実数 `t` について `0 ≤ t ^ 2` の証明になります。

### 使用例

実数 t に対しゴールが `0 ≤ t ^ 2` のとき、次のように書けます。

```lean
exact sq_nonneg t
```

2乗の非負性を示します。

変数や仮定の名前は例です。実際のゴールに合わせて読み替えてください。
-/
TheoremDoc sq_nonneg as "2乗は0以上（sq_nonneg）"

/-- `push Not` は、否定を式の内側へ移します。例えば `¬ (∀ x, P x)` は `∃ x, ¬ P x` になります。`push Not at h` は仮定 `h` を書き換えます。`push +distrib Not at h` は「かつ」の否定を「または」の形にします。 -/
TacticDoc push
