import GameApi

/-- `rcases ha with ⟨k, hk⟩` は、存在を表す仮定 `ha` から整数 `k` とその性質 `hk` を取り出します。`rcases h with hp | hq` は、`h : P ∨ Q` を、`P` が成り立つ場合と `Q` が成り立つ場合に分けます。 -/
TacticDoc rcases

/-- `unfold 名前` は、ゴールにある名前をその定義の内容に置き換えます。例えば `unfold IsEven` は、偶数であることを、2倍すると元の数になる整数が存在することに書き換えます。 -/
TacticDoc unfold

/-- `use k` は、存在を示すゴールで具体例 `k` を指定します。残ったゴールで、その具体例の性質を証明します。 -/
TacticDoc use

/-- `rw [hk]` は、等式 `hk` を左から右に使ってゴールを書き換えます。 -/
TacticDoc rw

/-- `norm_num` は、数値を含む式を計算します。定数だけの等式の証明などに使えます。 -/
TacticDoc norm_num

/-- `ring` は、足し算、掛け算、累乗からなる多項式を整理し、両辺が等しければ証明を閉じます。 -/
TacticDoc ring

/-- `intro` は、ゴールの冒頭にある全称量化や含意を導入します。例えば `P → Q` を示すときの `intro hp` は仮定 `hp : P` を追加してゴールを `Q` にします。`∀ x, R x` を示すときの `intro x` は任意の `x` を取り、ゴールを `R x` にします。 -/
TacticDoc intro

/-- `exact hp` は、いまのゴールを示す証明として `hp` を使います。`hp` の型がゴールと一致すれば、そのゴールを閉じます。 -/
TacticDoc exact

/-- `constructor` は、例えば `P ∧ Q` を示すゴールを、`P` と `Q` をそれぞれ示すゴールに分けます。`P ↔ Q` に使うと、二つの向きの含意を示すゴールになります。 -/
TacticDoc constructor

/-- `left` は、`P ∨ Q` を示すゴールで、左側の `P` を示す方を選びます。 -/
TacticDoc left

/-- `right` は、`P ∨ Q` を示すゴールで、右側の `Q` を示す方を選びます。 -/
TacticDoc right

/-- `apply h` は、`h` の結論がいまのゴールになるときに使います。`h` を使うために必要な前提が、新しいゴールになります。一方、`apply h at hp` は、すでに得た仮定 `hp` に `h` を適用し、そこから導かれる事実を同じ名前で使えるようにします。 -/
TacticDoc apply

/-- `contradiction` は、仮定に `hp : P` と `hnp : ¬ P` のような明らかな矛盾があれば、それを見つけて現在のゴールを閉じます。例えば `intro hp` の後で、この2つの仮定がそろっていれば使えます。 -/
TacticDoc contradiction

/-- `exfalso` はゴールを `False` に切り替えます。仮定から矛盾を示せれば、その場合のゴールが閉じます。 -/
TacticDoc exfalso

/-- `have h : P := by ...` は、証明の途中で命題 `P` を示し、その証明に `h` という名前を付けます。以後は `h` を仮定のように使えます。 -/
TacticDoc «have»

/-- `omega` は整数の足し算や定数倍を含む等式・不等式を自動的に調べます。例えば `hk : 5 = 10 * k`（`k : ℤ`）という仮定があれば、整数では成立しない等式として矛盾を示せます。 -/
TacticDoc omega

