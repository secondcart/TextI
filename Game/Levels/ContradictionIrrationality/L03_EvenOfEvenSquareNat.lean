import Game.Doc.ContradictionIrrationality
import Game.Levels.ContradictionIrrationality.L11_IsEvenIffDvd
import Game.Levels.ContrapositionParity


/--
**Leanでの定理名：** `even_of_even_square_nat`

### 数学的な意味

自然数の2乗が2で割り切れるなら、もとの自然数も2で割り切れます。

### 使用例

自然数 n に対しゴールが `2 ∣ n` のとき、次のように書けます。

```lean
apply even_of_even_square_nat
```

`2 ∣ n ^ 2` を示します。

変数や仮定の名前は例です。実際のゴールに合わせて読み替えてください。
-/
TheoremDoc even_of_even_square_nat as "2乗が偶数ならもとの自然数も偶数（even_of_even_square_nat）"

World "ContradictionIrrationality"
Level 6
Title "2乗が偶数ならもとの自然数も偶数"

Introduction "
### 割り切れることを表す
自然数を `1, 2, 3, …` とする流儀もあります。Lean の `ℕ` は `0, 1, 2, …` からなる型です。`(n : ℤ)` と書くと、自然数 `n` を同じ値の整数として扱えます。

`a ∣ b` は「`b` は `a` で割り切れる」と読みます。自然数の場合、ある自然数 `k` について `b = a * k` と書けるという意味です。たとえば `6 = 2 * 3` なので `2 ∣ 6` が成り立ちます。`2 ∣ n` は自然数 `n` が偶数であることを表します。

証明欄で `\\dvd` と入力して Tab キーを押すと、`∣` が入ります。

### 整数で証明した偶数の性質を使う
第5回で、整数の2乗が偶数なら、元の整数も偶数だと証明しました。今回は、自然数についての仮定をいったん整数の条件に移して、この定理を使います。最後に自然数の整除に戻します。

### 型と条件の見取り図
| 段階 | 型 | 条件 |
| --- | --- | --- |
| 出発 | ℕ | `2 ∣ n ^ 2` |
| 整数に移す | ℤ | `(2 : ℤ) ∣ (n : ℤ) ^ 2` → `IsEven ((n : ℤ) ^ 2)` |
| 整数の定理 | ℤ | `IsEven (n : ℤ)` → `(2 : ℤ) ∣ (n : ℤ)` |
| 結論 | ℕ | `2 ∣ n` |

型を変える操作と、整除を偶数の定義に言い換える操作は別です。自然数の値を保ったまま整数へ移してから定理を使い、最後に自然数へ戻します。
"

/-- `2 ∣ n ^ 2` から `2 ∣ n` を示してください。 -/
Statement even_of_even_square_nat (n : ℕ)
    (h : 2 ∣ n ^ 2) : 2 ∣ n := by
  Hint (strict := true) "最初の段階は自然数から整数への移動です。補助命題は証明と一緒に入力します。`have hZ : (2 : ℤ) ∣ ({n} : ℤ) ^ 2 := by exact_mod_cast {h}` と書きましょう。完了すると名前の付いた事実を元のゴールで利用できます。"
  have hZ : (2 : ℤ) ∣ (n : ℤ) ^ 2 := by exact_mod_cast h
  Hint (strict := true) "第5問の同値をゴールで使います。補助命題は証明と一緒に入力します。`have hsq : IsEven (({n} : ℤ) ^ 2) := by rw [isEven_iff_two_dvd]; exact {hZ}` と書きましょう。完了すると名前の付いた事実を元のゴールで利用できます。"
  have hsq : IsEven ((n : ℤ) ^ 2) := by rw [isEven_iff_two_dvd]; exact hZ
  Hint (strict := true) "第5回の定理 `even_of_even_square_custom` によって、整数の2乗が偶数なら整数そのものも偶数です。補助命題は証明と一緒に入力します。`have hn : IsEven ({n} : ℤ) := by apply even_of_even_square_custom; exact {hsq}` と書きましょう。完了すると名前の付いた事実を元のゴールで利用できます。"
  have hn : IsEven (n : ℤ) := by apply even_of_even_square_custom; exact hsq
  Hint (strict := true) "今度は整数の偶数から整除に戻ります。補助命題は証明と一緒に入力します。`have hd : (2 : ℤ) ∣ ({n} : ℤ) := by rw [← isEven_iff_two_dvd]; exact {hn}` と書きましょう。完了すると名前の付いた事実を元のゴールで利用できます。"
  have hd : (2 : ℤ) ∣ (n : ℤ) := by rw [← isEven_iff_two_dvd]; exact hn
  Hint "最後に、整数の整除を自然数の整除に戻します。`exact_mod_cast {hd}` と入力しましょう。"
  exact_mod_cast hd

NewTactic exact_mod_cast

Conclusion "5つの段階を通りました。(1) 自然数の整除を整数の整除に移す、(2) `isEven_iff_two_dvd` で偶数に言い換える、(3) 第5回の定理で平方から元の数へ進む、(4) 整除に戻す、(5) 自然数に戻す、です。`rw [定理]` は同値の書き換え、`rw [← 定理]` は逆向きの書き換えです。`exact_mod_cast` は型の違いを吸収して同じ数値関係を使います。"
