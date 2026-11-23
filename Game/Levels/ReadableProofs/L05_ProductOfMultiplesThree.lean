import Game.Doc.ReadableProofs

/-- 二つの整数がどちらも3の倍数なら、その積は9の倍数です。 -/
TheoremDoc product_of_multiples_three as "二つの3の倍数の積は9の倍数"

World "ReadableProofs"
Level 5
Title "二つの3の倍数の積は9の倍数"

Introduction "
### 型から分かることと、根拠を書くこと
`ha` から `a = 3 * k` となる整数 `k` を、`hb` から `b = 3 * l` となる整数 `l` を取り出します。対応する数と等式に別々の名前を付けると、どの仮定を使っているか読み取れます。

`k` と `l` はどちらも `ℤ` なので、Lean は `k * l` も `ℤ` として扱います。そこで `k * l` を候補に選び、`a * b = 9 * (k * l)` の根拠を `calc` で順に示します。`--` から行末まではコメントです。証明の段階を読み手に伝えるために使えます。

定理名 `product_of_multiples_three` は、あとでこの結果を参照するときに使えます。
"

/-- 3の倍数である二つの整数の積が9の倍数になることを示してください。 -/
Statement product_of_multiples_three
    (a b : ℤ)
    (ha : ∃ k : ℤ, a = 3 * k)
    (hb : ∃ l : ℤ, b = 3 * l) :
    ∃ m : ℤ, a * b = 9 * m := by
  Hint "`rcases {ha} with ⟨k, hk⟩` で、`a` に対応する整数と等式を取り出しましょう。"
  -- それぞれ別の整数を取り出す。
  rcases ha with ⟨k, hk⟩
  Hint "`rcases {hb} with ⟨l, hl⟩` で、`b` に対応する整数と等式を取り出しましょう。"
  rcases hb with ⟨l, hl⟩
  Hint "二つの3を掛けると9になるので、`refine ⟨{k} * {l}, ?_⟩` で候補を選びましょう。残るゴールは、候補が満たすべき等式です。"
  -- 9の倍数であることを示すための整数を選ぶ。
  refine ⟨k * l, ?_⟩
  Hint "`rw` で `{a}` と `{b}` を仮定の等しい式に置き換え、`ring` で掛け算を整理します。Typewriter では Ctrl+Enter で改行し、次のまとまり全体を一度に実行しましょう。

```lean
calc
  {a} * {b} = (3 * {k}) * (3 * {l}) := by
    rw [{hk}, {hl}]
  _ = 9 * ({k} * {l}) := by
    ring
```"
  -- 仮定で書き換えたあと、二つの3をまとめる。
  calc
    a * b = (3 * k) * (3 * l) := by
      rw [hk, hl]
    _ = 9 * (k * l) := by
      ring

Conclusion "二つの仮定から得た整数を掛け合わせ、積がその整数の9倍になることを示しました。証明した結果は定理名から参照できます。"
