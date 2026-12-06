import Game.Doc.ProofPlanning

/--
**Leanでの定理名：** `divides_transitive`

### 数学的な意味

整数 `a` が `b` を割り切り、`b` が `c` を割り切るとき、`a` は `c` も割り切ります。

### 使用例

整数 a, b, c と `hab : a ∣ b`、`hbc : b ∣ c` があるとき、次のように書けます。

```lean
exact divides_transitive a b c hab hbc
```

ゴール `a ∣ c` を示します。

変数や仮定の名前は例です。実際のゴールに合わせて読み替えてください。
-/
TheoremDoc divides_transitive as "整数の整除関係の推移性（divides_transitive）"

World "ProofPlanning"
Level 1
Title "定義から整除関係の推移性を示す"

Introduction "
### 二つの整除関係をつなぐ
`a ∣ b` と `b ∣ c` から `a ∣ c` を導きます。整除関係を定義に戻すと、`b = a * m` と `c = b * n` を満たす整数が得られます。この二つの等式をつないで、`c = a * q` を満たす整数 `q` を考えましょう。

今回は定義から推移性を証明します。クリア後には Mathlib の定理を使った別解も紹介します。
"

/-- `a` が `b` を割り切り、`b` が `c` を割り切るとき、`a` が `c` を割り切ることを示してください。 -/
Statement divides_transitive
    (a b c : ℤ)
    (hab : a ∣ b)
    (hbc : b ∣ c) :
    a ∣ c := by
  Hint "`rcases {hab} with ⟨m, hm⟩` で、`{b}` を `{a}` の何倍と書けるか取り出しましょう。"
  rcases hab with ⟨m, hm⟩
  Hint "`rcases {hbc} with ⟨n, hn⟩` で、`{c}` を `{b}` の何倍と書けるか取り出しましょう。"
  rcases hbc with ⟨n, hn⟩
  Hint (hidden := true) "二つの等式をつなぐと `{c} = ({a} * {m}) * {n} = {a} * ({m} * {n})` になります。証人は `{m} * {n}` です。`refine ⟨{m} * {n}, ?_⟩` で選びましょう。"
  refine ⟨m * n, ?_⟩
  Hint (hidden := true) "仮定の等式をつないで、残った等式を示しましょう。`rw [{hn}]` と `rw [{hm}]` で、手元にある等式を順に代入します。各タクティクを1行ずつ入力し、ゴールの変化を確認しましょう。

```lean
rw [{hn}]
rw [{hm}]
ring
```"
  rw [hn]
  rw [hm]
  ring

NewTheorem dvd_trans

Conclusion "二つの仮定を定義に戻すと b=am、c=bn です。したがって c=bn=(am)n=a(mn) となり、証人 mn が得られます。これが整除関係の推移性です。

### 証明済みの定理を使う別解
Mathlib の定理 `dvd_trans` も、整除関係の推移性を表します。Theorems で定理の型を確認すると、`hab : a ∣ b` と `hbc : b ∣ c` を順に受け取り、`a ∣ c` の証明を返すことが分かります。元のゴールは次の一行でも証明できます。

```lean
exact dvd_trans hab hbc
```

今回証明した `divides_transitive` も、後の問題で同じ整数の整除関係をつなぐ際に使えます。定義から示した事実を定理として再利用することで、証明を毎回書き直す必要がなくなります。"
