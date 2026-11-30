import GameApi

/-- `rcases ha with ⟨k, hk⟩` は、存在を表す仮定 `ha` から整数 `k` とその性質 `hk` を取り出します。`rcases h with hp | hq` は、`h : P ∨ Q` を、`P` が成り立つ場合と `Q` が成り立つ場合に分けます。 -/
TacticDoc rcases

/-- `unfold 名前` は、ゴールにある名前をその定義の内容に置き換えます。例えば `unfold IsEven` は、偶数であることを、2倍すると元の数になる整数が存在することに書き換えます。 -/
TacticDoc unfold

/-- `use k` は存在命題の証人を指定します。数値だけでなく変数を含む式も選べます。残ったゴールで、その証人が条件を満たすと示します。 -/
TacticDoc use

/-- `rw [hk]` は等式 `hk` を左から右に使ってゴールを書き換えます。`rw [← hk]` なら逆方向、`rw [hk] at h` なら仮定 `h` を書き換えます。 -/
TacticDoc rw

/-- `norm_num` は、数値を含む式を計算します。定数だけの等式の証明などに使えます。 -/
TacticDoc norm_num

/-- `ring` は、可換な半環・環などで足し算、掛け算、自然数指数の累乗などからなる多項式を整理し、両辺が同じになる等式を証明します。任意の等式や不等式を解くものではありません。 -/
TacticDoc ring

/-- `intro` は、ゴールの冒頭にある全称量化や含意を導入します。例えば `P → Q` を示すときの `intro hp` は仮定 `hp : P` を追加してゴールを `Q` にします。`∀ x, R x` を示すときの `intro x` は任意の `x` を取り、ゴールを `R x` にします。 -/
TacticDoc intro

/-- `exact hp` は、いまのゴールを示す証明として `hp` を使います。`hp` の型がゴールと定義上同じなら、そのゴールを閉じます。 -/
TacticDoc exact

/-- `constructor` は、例えば `P ∧ Q` を示すゴールを、`P` と `Q` をそれぞれ示すゴールに分けます。`P ↔ Q` に使うと、二つの向きの含意を示すゴールになります。このゲームでは `·` を使わず、最初のゴールから順に一手ずつ証明します。 -/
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

/-- `have h : P := hp` は証明 `hp : P` に名前を付け、仮定 `h : P` を追加します。補助命題を一手ずつ証明する場合は `obtain h : P` を使います。 -/
TacticDoc «have»

/-- `obtain h : P` は補助命題 `P` を先頭のゴールにします。そのゴールを同じ字下げのタクティクで証明すると、元のゴールに戻り `h : P` を使えます。`obtain ⟨k, hk⟩ := h` は存在命題の証人と性質を取り出す書き方です。 -/
TacticDoc obtain

/-- `omega` は整数の足し算や定数倍を含む等式・不等式を自動的に調べます。例えば `hk : 5 = 10 * k`（`k : ℤ`）という仮定があれば、整数では成立しない等式として矛盾を示せます。 -/
TacticDoc omega

