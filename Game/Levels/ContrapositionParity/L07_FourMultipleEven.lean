import Game.Doc.ContrapositionParity
import Game.Topics.Multiples

def MultipleOfFour (n : ℤ) : Prop :=
  MultipleOf 4 n

/--
**Leanでの定義名：** `MultipleOfFour`

### 数学的な意味

`MultipleOfFour n` は、整数 `n` をある整数の4倍として書けるという命題です。

### 使用例

整数 n に対しゴールが `MultipleOfFour n` のとき、次のように書けます。

```lean
unfold MultipleOfFour
```

`MultipleOf 4 n` に変わります。さらに `unfold MultipleOf` で存在命題に展開できます。

変数や仮定の名前は例です。実際のゴールに合わせて読み替えてください。
-/
DefinitionDoc MultipleOfFour as "4の倍数の定義（MultipleOfFour）"

/--
**Leanでの定理名：** `four_multiple_even`

### 数学的な意味

4の倍数は偶数です。

### 使用例

整数 n に対しゴールが `IsEven n` のとき、次のように書けます。

```lean
apply four_multiple_even
```

`MultipleOfFour n` を示します。

変数や仮定の名前は例です。実際のゴールに合わせて読み替えてください。
-/
TheoremDoc four_multiple_even as "4の倍数は偶数（four_multiple_even）"

World "ContrapositionParity"
Level 7
Title "4の倍数は偶数"

Introduction "
### 4の倍数を2倍の形で書く
4の倍数とは、ある整数を4倍した数です。たとえば `12 = 4 * 3` なので12は4の倍数です。`MultipleOfFour n` は、第2回の倍数の定義に4を入れた書き方です。

```lean
def MultipleOfFour (n : ℤ) : Prop :=
  MultipleOf 4 n
```

定義に戻すと、`n = 4 * k` を満たす整数 `k` が存在するという意味です。`4 * k` は、`k` を2倍してからもう一度2倍した数です。この見方で、任意の4の倍数が偶数でもあることを示しましょう。
"

/-- `n` が4の倍数なら偶数であることを示してください。 -/
Statement four_multiple_even (n : ℤ) :
    MultipleOfFour n → IsEven n := by
  Hint "`intro h` で、`{n}` が4の倍数だという仮定を受け取ります。"
  intro h
  Hint "`MultipleOfFour` は `MultipleOf 4 n` の略です。`unfold MultipleOfFour at {h}` で、まずその定義を仮定の中で開きましょう。"
  unfold MultipleOfFour at h
  Hint "続いて `unfold MultipleOf at {h}` とすると、`{n} = 4 * k` となる整数 `k` が存在する、という命題に変わります。"
  unfold MultipleOf at h
  Hint "`rcases {h} with ⟨k, hk⟩` で、整数 `k` と、`{n}` が `4 * k` になるという等式 `hk` を取り出しましょう。"
  rcases h with ⟨k, hk⟩
  Hint "`unfold IsEven` で、ゴールを2倍の形で書ける整数が存在するという命題に変えましょう。"
  unfold IsEven
  Hint "`4 * {k}` は `2 * (2 * {k})` と同じなので、`use 2 * {k}` で整数を指定しましょう。"
  use 2 * k
  Hint "`rw [{hk}]` で `{n}` を `4 * {k}` に置き換えましょう。"
  rw [hk]
  Hint "両辺を整理すると同じ式になります。`ring` で確かめましょう。"
  ring

NewDefinition MultipleOfFour

Conclusion "`MultipleOfFour` と `MultipleOf` を順に展開すると `∃ k : ℤ, n = 4 * k` となります。その整数 `k` に対して `2 * k` を選べば、`n = 4 * k = 2 * (2 * k)` と表せるので偶数です。ここでは `unfold ... at h` により、**ゴールではなく仮定の定義を開く**操作も練習しました。"
