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
### 整除関係を五つの手順で整理する
1. 仮定は `a ∣ b` と `b ∣ c` です。`a ∣ b` は「`a` が `b` を割り切る」と読みます。
2. 結論は `a ∣ c` です。
3. 仮定を定義に戻すと、`b = a * m` と `c = b * n` を満たす整数 `m` と `n` が手に入ります。
4. 結論を示すために、`c = a * q` を満たす整数 `q` を作ります。
5. `c = b * n` に `b = a * m` を代入すると、`c = a * q` の形にできるでしょうか。`q` に入る整数をまず自分で考えましょう。

証人を考えることと、選んだ証人が条件を満たすことを証明することは別の作業です。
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

Conclusion "結論を定義に戻して必要な整数の形を先に決め、二つの仮定からその整数を作りました。

### 五つの手順の答え合わせ
① a,b,c は整数で、a∣b と b∣c が仮定。② 結論は a∣c。③ b=am と c=bn を取り出す。④ c=aq を満たす整数 q が必要。⑤ c=bn=(am)n=a(mn) なので q=mn と選び、等式を示す。積 mn は整数であることも確認しましょう。

次の問題では、同じ結論を証明済みの定理から導きます。"
