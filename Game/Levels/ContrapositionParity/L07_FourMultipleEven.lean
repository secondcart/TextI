import Game.Doc.ContrapositionParity
import Game.Topics.Multiples
import Game.Levels.ContrapositionParity.L02_OddSquare
import Game.Levels.ContrapositionParity.L03_NotEvenIsOdd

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
**Leanでの定理名：** `square_multiple_of_four_even`

### 数学的な意味

整数 `n` の2乗が4の倍数なら、`n` は偶数です。

### 使用例

整数 n に対しゴールが `IsEven n` のとき、次のように書けます。

```lean
apply square_multiple_of_four_even
```

ゴールが `MultipleOfFour (n ^ 2)` になります。

変数や仮定の名前は例です。実際のゴールに合わせて読み替えてください。
-/
TheoremDoc square_multiple_of_four_even as "2乗が4の倍数なら元の整数は偶数（square_multiple_of_four_even）"

World "ContrapositionParity"
Level 7
Title "2乗が4の倍数なら元の整数は偶数"

Introduction "
### 対偶を利用して4の倍数を調べる
`MultipleOfFour n` は、第2回の倍数の定義を使って、整数 `n` が4の倍数であることを表します。

```lean
def MultipleOfFour (n : ℤ) : Prop :=
  MultipleOf 4 n
```

定義を順に開くと `∃ k : ℤ, n = 4 * k` です。今回の仮定は `n` 自身ではなく、その2乗が4の倍数であることです。

第5問で学んだ対偶法を応用します。元の命題の対偶は「`n` が偶数でなければ、`n ^ 2` は4の倍数ではない」です。第3問と第2問の定理をつなぐと、偶数ではない整数の2乗は奇数だと分かります。

### 仮定に定理を適用する：`apply ... at`
これまでの `apply 定理名` はゴールに定理を適用し、その定理の前提を新しいゴールにする操作でした。

今回は `apply 定理名 at 仮定名` を使い、すでにある仮定から新しい事実を導きます。例えば `f : P → Q` と `hp : P` があるとき、`apply f at hp` と書くと、仮定 `hp` が `hp : Q` に変わります。この例ではゴールは変わりません。

`hn : ¬ IsEven n` に第3問の定理を適用して `hn : IsOdd n` を得ます。さらに第2問の定理を適用すれば `hn : IsOdd (n ^ 2)` になります。今回は元の仮定を後で使わないので、同じ名前の仮定を置き換えて進めます。元の仮定も残したい場合は、これまでの `have ... := by ...` が便利です。

もし奇数である `n ^ 2` が4の倍数でもあれば、ある整数 `k` と `s` について `n ^ 2 = 2 * k + 1` と `n ^ 2 = 4 * s` が同時に成り立ちます。二つの等式が両立しないことを示しましょう。

第2回の倍数の問題とは異なり、今回は証人を直接作るのではなく、既習の定理と対偶を組み合わせて証明します。
"

/-- 整数 `n` の2乗が4の倍数なら `n` は偶数であることを示してください。 -/
Statement square_multiple_of_four_even (n : ℤ) :
    MultipleOfFour (n ^ 2) → IsEven n := by
  Hint "`contrapose` で、対偶 `¬ IsEven n → ¬ MultipleOfFour (n ^ 2)` を示すゴールに変えましょう。"
  contrapose
  Hint "`intro hn` で、`{n}` が偶数ではないという仮定を受け取ります。"
  intro hn
  Hint (strict := true) "第3問の `not_even_is_odd` を、ゴールではなく仮定 `{hn} : ¬ IsEven {n}` に適用します。`apply not_even_is_odd at {hn}` と書くと、同じ名前で `{hn} : IsOdd {n}` が得られます。"
  apply not_even_is_odd at hn
  Hint (strict := true) "仮定 `{hn}` は `{n}` が奇数であることを表しています。第2問の `odd_square_custom` を使い、`apply odd_square_custom at {hn}` と入力しましょう。すると `{hn} : IsOdd ({n} ^ 2)` に変わります。"
  apply odd_square_custom at hn
  Hint (strict := true) "ゴールは4の倍数ではないことです。`intro hfour` で、反対に2乗が4の倍数だと仮定します。"
  intro hfour
  Hint (strict := true) "`rcases {hn} with ⟨k, hk⟩` で、奇数を表す整数と等式 `hk : {n} ^ 2 = 2 * k + 1` を取り出しましょう。"
  rcases hn with ⟨k, hk⟩
  Hint (strict := true) "`rcases {hfour} with ⟨s, hs⟩` で、4の倍数を表す整数と等式 `hs : {n} ^ 2 = 4 * s` を取り出しましょう。定義は `rcases` が必要に応じて開いてくれます。"
  rcases hfour with ⟨s, hs⟩
  Hint "`{hk}` と `{hs}` の右辺は、片方が奇数でもう片方が偶数です。共通の左辺を消すと整数の一次式の矛盾になるので、`omega` を使いましょう。"
  omega

NewDefinition MultipleOfFour

Conclusion "
対偶を取ると、偶数ではない整数は奇数であること、奇数の2乗も奇数であることを利用できます。もしその2乗が4の倍数なら `4 * s = 2 * k + 1` となり、整数の偶奇に矛盾します。したがって元の命題が成り立ちます。

`omega` はここで2乗そのものを計算するのではなく、二つの等式に共通する `n ^ 2` を消去して得られる整数の一次式の矛盾を処理します。

`rcases` の前に `unfold MultipleOfFour at hfour`、続いて `unfold MultipleOf at hfour` と書いて、仮定の定義を明示的に開く方法もあります。

### 別解：`have` で元の仮定を残す
`apply ... at` を使わずに、次のように補助命題を一つずつ追加する方法でも証明できます。

```lean
contrapose
intro hn
have hodd : IsOdd n := by apply not_even_is_odd; exact hn
have hsq : IsOdd (n ^ 2) := by apply odd_square_custom; exact hodd
intro hfour
rcases hfour with ⟨k, hk⟩
rcases hsq with ⟨l, hl⟩
omega
```

この方法では、`hn : ¬ IsEven n` を残したまま、`hodd` と `hsq` を新たに追加します。模範解答の `apply ... at hn` は、元の仮定を置き換えることで同じ推論を進めています。元の仮定が後で必要かどうかに応じて使い分けましょう。どちらの証明方法でも構いません。

次の問題では、仮定と結論を入れ替えた逆も成り立つかを調べます。第1問の例では逆が偽でしたが、今回もそうなるとは限りません。
"
