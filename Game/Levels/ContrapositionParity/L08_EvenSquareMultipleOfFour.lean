import Game.Levels.ContrapositionParity.L07_FourMultipleEven

/--
**Leanでの定理名：** `even_square_multiple_of_four`

### 数学的な意味

整数 `n` が偶数なら、その2乗は4の倍数です。

### 使用例

ゴールが `MultipleOfFour (n ^ 2)` のとき、次のように書けます。

```lean
apply even_square_multiple_of_four
```

ゴールが `IsEven n` になります。仮定 `hn : IsEven n` があれば `exact hn` で証明できます。

変数や仮定の名前は例です。実際のゴールに合わせて読み替えてください。
-/
TheoremDoc even_square_multiple_of_four as "偶数の2乗は4の倍数（even_square_multiple_of_four）"

World "ContrapositionParity"
Level 8
Title "逆を調べる：偶数の2乗は4の倍数"

Introduction "
### 逆が成り立つ例
第7問では「2乗が4の倍数なら元の整数は偶数」を示しました。`P` を `MultipleOfFour (n ^ 2)`、`Q` を `IsEven n` と置くと、元の命題は `P → Q` です。今回はその逆 `Q → P` を証明します。

偶数 `n` は、ある整数 `k` を用いて `n = 2 * k` と表せます。2乗すると `(2 * k) ^ 2 = 4 * k ^ 2` です。4倍する前の整数を何に選べばよいか考えましょう。

元の命題と異なり、この向きは定義から直接証明するのが自然です。第2回で学んだ倍数の証明を、今回は2乗を含む等式へ応用します。
"

/-- 偶数の2乗が4の倍数であることを示してください。 -/
Statement even_square_multiple_of_four (n : ℤ) :
    IsEven n → MultipleOfFour (n ^ 2) := by
  Hint "`intro hn` で、`{n}` が偶数であることを仮定します。"
  intro hn
  Hint "`rcases {hn} with ⟨k, hk⟩` で、`{n} = 2 * k` を満たす整数を取り出しましょう。"
  rcases hn with ⟨k, hk⟩
  Hint "`unfold MultipleOfFour MultipleOf` で二つの定義を順番に開き、4倍する前の整数が存在することを示すゴールに変えましょう。"
  unfold MultipleOfFour MultipleOf
  Hint "`(2 * {k}) ^ 2 = 4 * ({k} ^ 2)` なので、`use {k} ^ 2` で証人を選びましょう。"
  use k ^ 2
  Hint "`rw [{hk}]` で `{n}` を `2 * {k}` に置き換えましょう。"
  rw [hk]
  Hint "両辺は同じ多項式です。`ring` で確かめましょう。"
  ring

Conclusion "
`n = 2 * k` と書けるので、`n ^ 2 = (2 * k) ^ 2 = 4 * k ^ 2` です。`k ^ 2` は整数だから `n ^ 2` は4の倍数です。

第7問と合わせると、整数 `n` が偶数であることと、その2乗が4の倍数であることは同値です。このように、元の命題が真で、逆も真になる例があります。

| 種類 | 形 | 整数 n についての主張 | 真偽 |
|---|---|---|---|
| 元の命題 | `P → Q` | 2乗が4の倍数なら偶数 | 真 |
| 逆 | `Q → P` | 偶数なら2乗は4の倍数 | 真 |
| 裏 | `¬ P → ¬ Q` | 2乗が4の倍数でなければ偶数でない | 真 |
| 対偶 | `¬ Q → ¬ P` | 偶数でなければ2乗は4の倍数でない | 真 |

元の命題と対偶、逆と裏はそれぞれ真偽が一致します。第12問では、今回の定理を使って裏を証明します。第1問の「4の倍数なら偶数」では逆と裏が偽だったことと比較してください。
"
