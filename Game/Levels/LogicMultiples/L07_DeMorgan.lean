import Game.Doc

World "LogicMultiples"
Level 7
Title "「または」を否定する"

Introduction "
### ド・モルガンの法則を証明する
今回は `¬ (P ∨ Q) ↔ (¬ P ∧ ¬ Q)` を示します。左辺は「P と Q のどちらも成り立たない」、右辺は「P が成り立たず、しかも Q も成り立たない」という意味です。

`constructor` で同値の二方向に分け、最初のゴールから順番に証明しましょう。

### 否定の定義と `intro` の復習
第6問で見たように、Lean では `¬ P` は `P → False` と定義されています。`False` は証明できれば矛盾を得たことになる命題です。

ゴールが `¬ P` のときは、ゴールが `P → False` であると考えます。第1問で含意を証明したときと同じように、`intro hp` と入力すると、前提 `P` の証明が仮定 `hp : P` として加わり、結論 `False` が新しいゴールになります。`intro` が矛盾を見つけたわけではありません。ここから矛盾を導く必要があります。

同様に、`¬ Q` なら Q を仮定し、`¬ (P ∨ Q)` なら `P ∨ Q` を仮定して `False` を示します。否定のために新しいタクティクを覚える必要はありません。

### 左から右：否定の仮定を `apply` で使う
`¬ (P ∨ Q)` を仮定し、例えば `intro hnporq` と名前を付けます。`hnporq` は特別な命令ではなく、自分で付ける仮定の名前です。`intro h` とした場合は、同じ仮定が `h` という名前になります。`apply` の後ろには、実際に使いたい仮定や定理の名前を書きます。

`¬ P ∧ ¬ Q` は連言なので、`constructor` で二つの否定を示すゴールに分けます。まず `¬ P` を示すため、P を仮定します。

このときの仮定 `hnporq : ¬ (P ∨ Q)` は、定義によって `hnporq : (P ∨ Q) → False` として使えます。現在のゴールが `False` なら、`apply hnporq` で `P ∨ Q` が新しいゴールになります。第5問で `apply hpr` によって `R` を `P` に変えたときと同じ考え方です。

P の証明が手元にあるので、第4問で学んだ `left` と `exact` が使えます。`¬ Q` を示すときは、Q の証明を使うには `left` と `right` のどちらを選ぶべきか考えてみましょう。

### 右から左：二つの否定を取り出し、場合分けする
`¬ P ∧ ¬ Q` を仮定し、例えば `h` という名前を付けます。第1回では `rcases` で存在命題から整数と等式を取り出しました。連言も `rcases h with ⟨hnp, hnq⟩` と書けば、左側と右側の証明を別々の仮定として取り出せます。

- `hnp : ¬ P`（`P → False`）
- `hnq : ¬ Q`（`Q → False`）

次に `¬ (P ∨ Q)` を示すため、`P ∨ Q` を仮定し、第5問と同様に `rcases ... with hp | hq` で場合分けします。`⟨ ..., ... ⟩` は連言の両方を取り出し、`|` は選言を場合分けするための書き方です。

P が成り立つ場合、ゴールは `False` で、仮定には `hnp : P → False` として使える否定と `hp : P` があります。`apply hnp` でゴールを `P` に変え、`exact hp` でそのゴールを閉じます。P の証明を与えれば、もともと必要だった `False` の証明が得られるためです。

Q が成り立つ場合も、対応する否定と Q の証明を使って同じように示します。二つの場合が終われば、右から左の証明も完了します。
"

/-- `P ∨ Q` が成り立たないことと、`P` も `Q` も成り立たないことが同じ条件であると示してください。 -/
Statement (P Q : Prop) : ¬ (P ∨ Q) ↔ (¬ P ∧ ¬ Q) := by
  Hint (hidden := true) "同値を証明するので、`constructor` で二方向に分けましょう。"
  constructor
  Hint (hidden := true) "まず左から右です。`intro hnporq` で左辺の否定を仮定として受け取ります。名前は自由に付けられます。"
  intro hnporq
  Hint (hidden := true) "結論は `¬ P ∧ ¬ Q` です。`constructor` で二つの否定を証明するゴールに分けましょう。"
  constructor
  Hint (hidden := true) "`¬ P` は `P → False` です。`intro hp` で前提 P を仮定すると、結論の `False` がゴールになります。"
  intro hp
  Hint (hidden := true) "仮定 `{hnporq}` は `(P ∨ Q) → False` として使えます。`apply {hnporq}` で False を示すために必要な `P ∨ Q` をゴールにしましょう。"
  apply hnporq
  Hint (hidden := true) "仮定 `{hp}` は P の証明です。`left` で `P ∨ Q` の左側を選びます。"
  left
  Hint (hidden := true) "ゴールは P です。`exact {hp}` で閉じましょう。このゴールを閉じれば、最初の `¬ P` の証明が完了します。"
  exact hp
  Hint (hidden := true) "次は `¬ Q` です。`¬ Q` は `Q → False` なので、`intro hq` で Q を仮定します。"
  intro hq
  Hint (hidden := true) "前の場合と同じように、`apply {hnporq}` で False を示すゴールを `P ∨ Q` に変えましょう。"
  apply hnporq
  Hint (hidden := true) "今度は仮定 `{hq}` が Q の証明です。`right` で `P ∨ Q` の右側を選びます。"
  right
  Hint (hidden := true) "ゴールは Q です。`exact {hq}` で閉じれば、左から右の証明が完了します。"
  exact hq
  Hint (hidden := true) "今度は右から左です。`intro h` で `¬ P ∧ ¬ Q` を仮定として受け取りましょう。"
  intro h
  Hint (hidden := true) "導入した連言 `{h}` の二つの否定を、`rcases {h} with ⟨hnp, hnq⟩` で別々の仮定として取り出します。"
  rcases h with ⟨hnp, hnq⟩
  Hint (hidden := true) "ゴール `¬ (P ∨ Q)` は `(P ∨ Q) → False` です。`intro hpq` で選言を仮定します。"
  intro hpq
  Hint (hidden := true) "選言の仮定 `{hpq}` に `rcases {hpq} with hp | hq` を使い、P の場合と Q の場合に分けましょう。"
  rcases hpq with hp | hq
  Hint (hidden := true) "ゴールは False です。P の否定 `{hnp}` は `P → False` として使えるので、`apply {hnp}` で P を新しいゴールにします。"
  apply hnp
  Hint (hidden := true) "仮定 `{hp}` は P の証明なので、`exact {hp}` で P の場合を閉じます。"
  exact hp
  Hint (hidden := true) "Q の場合に移りました。Q の否定 `{hnq}` を `apply {hnq}` で使い、ゴールを Q に変えましょう。"
  apply hnq
  Hint (hidden := true) "ゴールと一致する仮定 `{hq}` を `exact {hq}` で渡せば、Q の場合も閉じ、証明が完了します。"
  exact hq

Conclusion "
### 紙に書く証明の振り返り
左から右：`¬ (P ∨ Q)` を仮定する。P が成り立つとすれば `P ∨ Q` が成り立って仮定に矛盾する。したがって `¬ P` が成り立つ。同様に `¬ Q` が成り立つので、`¬ P ∧ ¬ Q` が成り立つ。

右から左：`¬ P ∧ ¬ Q` を仮定する。`P ∨ Q` が成り立つと仮定する。P が成り立つ場合は `¬ P` と矛盾し、Q が成り立つ場合は `¬ Q` と矛盾する。したがって `¬ (P ∨ Q)` が成り立つ。

### Lean の操作と数学の対応
- `intro`：`¬ A` を `A → False` と考え、A を仮定し、False を示すゴールにする。
- `apply`：否定の仮定を含意として使い、False を得るために必要な条件をゴールにする。
- `rcases`：連言の二つの証明を取り出す、または選言の二つの場合に分ける。
- `exact`：現在のゴールに対応する証明を渡す。まだ別のゴールがあれば、次のゴールに移る。

### 別の書き方：含意に証明を渡す（任意）
第5問のクリア後に紹介した関数適用を、否定にも使えます。`hnp : ¬ P` と `hp : P` があり、ゴールが `False` のとき、`apply hnp` と `exact hp` の二手を `exact hnp hp` の一手にまとめることもできます。

`hnp` は `P → False` として使えるので、P の証明 `hp` を渡した `hnp hp` は False の証明です。`exact hnp hp` は `exact (hnp hp)` と同じで、`exact` に二つの引数を別々に渡しているのではありません。`hnp hp` という一つの証明を渡しています。

復習：`hnq : ¬ Q` と `hq : Q` があるとき、False を示す `exact` の一行はどう書けるでしょうか。答えは `exact hnq hq` です。慣れるまでは `apply` と `exact` を分ける書き方で構いません。
"
