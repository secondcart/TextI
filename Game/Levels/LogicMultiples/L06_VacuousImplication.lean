import Game.Doc

World "LogicMultiples"
Level 6
Title "仮定が成り立たない場合の含意"

Introduction "
### 仮定が成り立たないときの「ならば」
`P → Q` が偽になるのは `P` が真で `Q` が偽の場合だけです。`P` が成り立たない場合、`P → Q` 全体は真になります。ただし、**`Q` そのものが真になるという意味ではありません。**

| `P` | `Q` | `P → Q` |
|---|---|---|
| 真 | 真 | 真 |
| 真 | 偽 | 偽 |
| 偽 | 真 | 真 |
| 偽 | 偽 | 真 |

Leanでは `¬ P` は `P → False` として扱われます。`False` は矛盾を表す命題です。今回は `hnp : ¬ P` があるので、`intro hp` で `P` を仮定すると、`hnp : ¬ P` と `hp : P` が同時に現れます。`contradiction` は、このような明らかに矛盾する仮定を見つけて、現在のゴールを閉じるタクティクです。
"

/-- `P` が成り立たないと分かっているとき、`P → Q` が成り立つことを示してください。 -/
Statement (P Q : Prop) (hnp : ¬ P) : P → Q := by
  Hint "`intro hp` で `{P}` を仮定しましょう。"
  intro hp
  Hint "`{hnp} : ¬ {P}` と `{hp} : {P}` がそろっています。両方が同時に成り立つことはありません。`contradiction` で矛盾を見つけましょう。"
  contradiction

NewTactic contradiction

Conclusion "
### 紙に書く証明
> `¬ P` を仮定する。`P → Q` を示すため、`P` が成り立つと仮定する。しかし `¬ P` と矛盾する。矛盾からは任意の命題 `Q` を導けるので、`P → Q` が成り立つ。

Leanでは `intro hp` によって `P` を仮定した後、`contradiction` が `hnp : ¬ P` と `hp : P` の矛盾を見つけてゴールを閉じました。ここで証明したのは条件付き命題 `P → Q` です。`Q` が単独で真だと分かったわけではありません。
"
