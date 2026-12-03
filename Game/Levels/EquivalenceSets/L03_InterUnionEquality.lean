import Game.Doc.EquivalenceSets

/--
**Leanでの定義・構成子名：** `Or.inl`

### 数学的な意味

`Or.inl hp` は、左の命題 `P` の証明 `hp` から `P ∨ Q` を示します。

### 使用例

`hp : P` があり、ゴールが `P ∨ Q` のとき、次のように書けます。

```lean
exact Or.inl hp
```

左側の証明から選言を示します。

変数や仮定の名前は例です。実際のゴールに合わせて読み替えてください。
-/
DefinitionDoc Or.inl as "またはの左側から証明を作る（Or.inl）"

/--
**Leanでの定義・構成子名：** `Or.inr`

### 数学的な意味

`Or.inr hq` は、右の命題 `Q` の証明 `hq` から `P ∨ Q` を示します。

### 使用例

`hq : Q` があり、ゴールが `P ∨ Q` のとき、次のように書けます。

```lean
exact Or.inr hq
```

右側の証明から選言を示します。

変数や仮定の名前は例です。実際のゴールに合わせて読み替えてください。
-/
DefinitionDoc Or.inr as "またはの右側から証明を作る（Or.inr）"

World "EquivalenceSets"
Level 6
Title "共通部分と和集合の分配を示す"

Introduction "
### 準備：二方向の包含
集合 X と Y が等しいことを示すには、X の任意の元が Y に属し、Y の任意の元が X に属することを示せば十分です。各方向の仮定と結論を言葉で確認しましょう。前問では所属の同値から集合の等号を示しました。次の第7問では二方向の包含から等号を導く定理を使います。

### 集合の等号を要素で調べる
二つの集合が等しいとは、どの要素も、一方に入るときにもう一方にも入るということです。集合の等号がゴールのときに `ext x` と書くと、任意の要素 `x` について、左の集合に入ることと右の集合に入ることが同値だと示すゴールになります。

### 「かつ」と「または」を組み替える
これまでと同じく、共通部分に入るとは両方の集合に入ること、和集合に入るとは少なくとも一方に入ることです。和集合がゴールのときは `left` または `right` でどちらの側を示すか選べます。共通部分がゴールのときは `constructor` で二つに分けられます。
"

/-- `A ∩ (B ∪ C)` と `(A ∩ B) ∪ (A ∩ C)` が同じ集合であることを示してください。 -/
Statement {α : Type*} (A B C : Set α) :
    A ∩ (B ∪ C) = (A ∩ B) ∪ (A ∩ C) := by
  Hint "`ext x` を実行して、集合の等号を一つの要素 `x` についての同値に変えましょう。"
  ext x
  Hint "`constructor` で、`{x}` が左の集合に入れば右にも入ることと、右の集合に入れば左にも入ることを示すゴールに分けましょう。"
  constructor
  Hint (hidden := true) "まず左から右です。`intro hx` で、`{x}` が左の集合に入るという仮定を受け取りましょう。"
  intro hx
  Hint (hidden := true) "`rcases {hx} with ⟨ha, hbc⟩` で、`{x}` が `{A}` に入ることと、`{B} ∪ {C}` に入ることを取り出しましょう。"
  rcases hx with ⟨ha, hbc⟩
  Hint (hidden := true) "`rcases {hbc} with hb | hc` で、和集合の二つの場合に分けましょう。"
  rcases hbc with hb | hc
  Hint (hidden := true) "`{x}` は `{B}` に入っているので、`left` で `{A} ∩ {B}` の側を選びましょう。"
  left
  Hint (hidden := true) "二つの所属の証明を `exact ⟨{ha}, {hb}⟩` で組にしましょう。"
  exact ⟨ha, hb⟩
  Hint (hidden := true) "`{x}` は `{C}` に入っているので、`right` で `{A} ∩ {C}` の側を選びましょう。"
  right
  Hint (hidden := true) "この場合も、`exact ⟨{ha}, {hc}⟩` で二つの証明を組にしましょう。"
  exact ⟨ha, hc⟩
  Hint "次は右から左です。`intro hx` で、`{x}` が右の和集合に入るという仮定を受け取りましょう。"
  intro hx
  Hint "`rcases {hx} with hab | hac` で、`{A} ∩ {B}` に入る場合と `{A} ∩ {C}` に入る場合に分けましょう。"
  rcases hx with hab | hac
  Hint "`rcases {hab} with ⟨ha, hb⟩` で、`{x}` が `{A}` と `{B}` のそれぞれに入ることを取り出します。"
  rcases hab with ⟨ha, hb⟩
  Hint "ゴールは `{x} ∈ {A} ∩ ({B} ∪ {C})` です。まず `constructor` で、二つの所属に分けましょう。"
  constructor
  Hint "`{x} ∈ {A}` は仮定 `{ha}` で示せます。`exact {ha}` と入力しましょう。"
  exact ha
  Hint "`{x} ∈ {B} ∪ {C}` では `left` で `{B}` の側を選びます。"
  left
  Hint "`{x} ∈ {B}` は仮定 `{hb}` で示せます。"
  exact hb
  Hint "`rcases {hac} with ⟨ha, hc⟩` で、`{x}` が `{A}` と `{C}` に入ることを取り出します。"
  rcases hac with ⟨ha, hc⟩
  Hint "同じく共通部分のゴールを `constructor` で二つに分けましょう。"
  constructor
  exact ha
  Hint "`{x} ∈ {B} ∪ {C}` では `right` で `{C}` の側を選びます。"
  right
  Hint "`{x} ∈ {C}` は仮定 `{hc}` で示せます。"
  exact hc

NewDefinition Or.inl Or.inr

Conclusion "
どの要素についても二つの集合に入る条件が同値なので、集合の等号を示せました。特に、`constructor`、`left`、`right` を使うと、共通部分と和集合への所属を順番に証明できます。

### 補足：`Or.inl` と `Or.inr`
Leanには、「または」の証明を一行で作る別の書き方もあります。例えば `ha : x ∈ A` と `hb : x ∈ B` があれば、`exact ⟨ha, Or.inl hb⟩` で `x ∈ A ∩ (B ∪ C)` を示せます。右側の `C` を使う場合は `Or.inr hc` と書けます。最初は `left` と `right` が使えれば十分です。
"
