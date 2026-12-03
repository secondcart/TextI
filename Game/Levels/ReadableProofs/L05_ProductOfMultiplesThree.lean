import Game.Doc.ReadableProofs

/--
**Leanでの定理名：** `product_of_multiples_three`

### 数学的な意味

二つの整数がどちらも3の倍数なら、その積は9の倍数です。

### 使用例

整数 a, b に対しゴールが `∃ m : ℤ, a * b = 9 * m` のとき、次のように書けます。

```lean
apply product_of_multiples_three
```

a と b がそれぞれ整数の3倍であることを存在命題として示します。

変数や仮定の名前は例です。実際のゴールに合わせて読み替えてください。
-/
TheoremDoc product_of_multiples_three as "二つの3の倍数の積は9の倍数（product_of_multiples_three）"

World "ReadableProofs"
Level 5
Title "二つの3の倍数の積は9の倍数"

Introduction "
### 型から分かることと、根拠を書くこと
`ha` から `a = 3 * k` となる整数 `k` を、`hb` から `b = 3 * l` となる整数 `l` を取り出します。対応する数と等式に別々の名前を付けると、どの仮定を使っているか読み取れます。

`k` と `l` はどちらも `ℤ` なので、Lean は `k * l` も `ℤ` として扱います。そこで `k * l` を候補に選び、`a * b = 9 * (k * l)` の根拠を `rw` と `ring` で順に示します。`--` から行末まではコメントです。証明の段階を読み手に伝えるために使えます。

この証明には `product_of_multiples_three` という名前が付いています。Leanでは名前を付けた定理を別の証明で使えますが、**ゲーム内で使える定理はTheorems欄などで利用を許可されたものに限られます**。この問題では、まず証明を読みやすく書くことに集中しましょう。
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
  Hint "`rw` で `a` と `b` を仮定の等しい式に置き換え、`ring` で掛け算を整理します。各タクティクを1行ずつ入力し、ゴールの変化を確認しましょう。

```lean
rw [{hk}, {hl}]
ring
```"
  -- 仮定で書き換えたあと、二つの3をまとめる。
  rw [hk, hl]
  ring

Conclusion "`ha` から得た `k` と `hb` から得た `l` を区別し、`k * l` を証人に選びました。最初に `rw [hk, hl]` で書き換え、次の行で `ring` を使って二つの3をまとめています。

この証明には `product_of_multiples_three` という定理名が付いています。ただし、ゲームの別の問題で使用できるかどうかは、Theorems欄での利用許可によります。"
