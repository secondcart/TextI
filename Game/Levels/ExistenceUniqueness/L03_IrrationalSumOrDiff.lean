import Game.Doc.EquivalenceSets
import Game.Levels.ContradictionIrrationality


World "ExistenceUniqueness"
Level 3
Title "発展：平方根を足した数と引いた数の少なくとも一方は無理数"

Introduction "
### 発展課題の読み方
この問題は第6回の無理数性の復習を兼ねます。まず紙で、二つの数が有理数なら差はどうなるかを考えます。次に型変換を含む Lean の証明を、(1) 場合分け、(2) 有理数 p と q の取り出し、(3) √2 の有理数表示との矛盾、に分けて進めましょう。最初からすべてを自力で入力する必要はありません。

### どちらが成立するかを決めずに証明する
実数 `x` について、`x + Real.sqrt 2` と `x - Real.sqrt 2` の少なくとも一方が無理数であることを示します。 `∨` は「または」を表し、両方が無理数である場合も含みます。

`x + Real.sqrt 2` が無理数なら、左側が成り立ちます。有理数なら、右側はどうなるでしょうか。どちらの場合かを個々の `x` について判定せず、場合分けから選言 `∨` を証明します。これは**古典論理による場合分けの証明**です。

第6回で示したとおり、`Real.sqrt 2` は無理数です。

### 有理数を実数として扱う書き方
第6回では、自然数 `q : ℕ` を実数の式で使うために `(q : ℝ)` と書きました。これは、自然数 `q` を実数として扱うための指定でした。

今回は、有理数についても同じ書き方を使います。`ℚ` は有理数の型なので、`q : ℚ` は「`q` が有理数である」ことを表します。一方、`(q : ℝ)` は、その有理数を**実数として扱う**ことを表します。`q` 自体の型が変わるわけではありません。

例えば、`x - Real.sqrt 2` は実数の式です。この式が有理数 `q` と等しいことを表すには、`x - Real.sqrt 2 = (q : ℝ)` と書きます。同じように、有理数 `p` に対して `x + Real.sqrt 2 = (p : ℝ)` と書けます。

この問題では `exists_rat_of_not_irrational` を使います。「実数 `t` が無理数でなければ、ある有理数 `p` を使って `t = (p : ℝ)` と表せる」という定理です。さらに `Irrational.ne_rat` は「無理数はどの有理数とも等しくない」ことを表します。

`push_cast` は、有理数の式 `(p - q) / 2` を実数に直したとき、足し算・引き算・割り算を実数側へ移して計算しやすくします。これらは証明の途中で必要になったらヒントを確認してください。

### 証人を選ぶ場合分けと、選言を示す場合分け
前の準備課題では、整数の偶奇に応じて n または n+1 という具体的な偶数を選べました。今回は、どちらが無理数かを必ずしも決定せずに、少なくとも一方が無理数であることを証明します。両方が有理数なら、その差も有理数です。差を計算すると何になりますか。その差が有理数であるなら、√2 について何が従うでしょうか。
"

/-- `x + Real.sqrt 2` と `x - Real.sqrt 2` の少なくとも一方が無理数であることを示してください。 -/
Statement (x : ℝ) :
    Irrational (x + Real.sqrt 2) ∨
    Irrational (x - Real.sqrt 2) := by
  Hint (strict := true) "左側が無理数かどうかを `by_cases hsum : Irrational ({x} + Real.sqrt 2)` で場合分けしましょう。"
  by_cases hsum : Irrational (x + Real.sqrt 2)
  left
  exact hsum
  right
  Hint "右側が無理数でないと仮定して矛盾を示します。`by_contra hdiff` とすると `hdiff : ¬ Irrational ({x} - Real.sqrt 2)` が得られます。"
  by_contra hdiff
  Hint (hidden := true) (strict := true) "`exists_rat_of_not_irrational` に `{hsum}` を使い、`{x} + √2` を有理数 `p` で表します。証人は既習の `rcases` で取り出せます。補助命題は証明と一緒に入力します。`have hp_exists : ∃ p : ℚ, {x} + Real.sqrt 2 = (p : ℝ) := by apply exists_rat_of_not_irrational; exact {hsum}` と書きましょう。完了すると名前の付いた事実を元のゴールで利用できます。"
  have hp_exists : ∃ p : ℚ, x + Real.sqrt 2 = (p : ℝ) := by apply exists_rat_of_not_irrational; exact hsum
  Hint (hidden := true) (strict := true) "仮定や定理から必要な情報を取り出します。例えば `rcases {hp_exists} with ⟨p, hp⟩` と入力しましょう。新しく付ける名前は自由です。"
  rcases hp_exists with ⟨p, hp⟩
  Hint (hidden := true) (strict := true) "同じ定理を `{hdiff}` にも使い、`{x} - √2` を別の有理数 `q` で表しましょう。補助命題は証明と一緒に入力します。`have hq_exists : ∃ q : ℚ, {x} - Real.sqrt 2 = (q : ℝ) := by apply exists_rat_of_not_irrational; exact {hdiff}` と書きましょう。完了すると名前の付いた事実を元のゴールで利用できます。"
  have hq_exists : ∃ q : ℚ, x - Real.sqrt 2 = (q : ℝ) := by apply exists_rat_of_not_irrational; exact hdiff
  Hint (hidden := true) (strict := true) "仮定や定理から必要な情報を取り出します。例えば `rcases {hq_exists} with ⟨q, hq⟩` と入力しましょう。新しく付ける名前は自由です。"
  rcases hq_exists with ⟨q, hq⟩
  Hint (hidden := true) (strict := true) "二つの等式を引くと `2 * √2 = {p} - {q}` です。`push_cast` で有理数の計算を実数側に移し、`linarith only [{hp}, {hq}]` で `√2 = ({p} - {q}) / 2` を示します。補助命題は証明と一緒に入力します。`have hsqrt : Real.sqrt 2 = ((({p} - {q}) / 2 : ℚ) : ℝ) := by push_cast; linarith only [{hp}, {hq}]` と書きましょう。完了すると名前の付いた事実を元のゴールで利用できます。"
  have hsqrt : Real.sqrt 2 = (((p - q) / 2 : ℚ) : ℝ) := by push_cast; linarith only [hp, hq]
  Hint (hidden := true) (strict := true) "`irrational_sqrt_two_custom` と `Irrational.ne_rat` から、`√2` はどの有理数とも等しくないと分かります。これを `hne` に取り出して、`hsqrt` と矛盾させましょう。補助命題は証明と一緒に入力します。`have hne : Real.sqrt 2 ≠ ((({p} - {q}) / 2 : ℚ) : ℝ) := by apply Irrational.ne_rat; exact irrational_sqrt_two_custom` と書きましょう。完了すると名前の付いた事実を元のゴールで利用できます。"
  have hne : Real.sqrt 2 ≠ (((p - q) / 2 : ℚ) : ℝ) := by apply Irrational.ne_rat; exact irrational_sqrt_two_custom
  Hint (hidden := true) (strict := true) "今のゴールを示すために、使える仮定や定理を適用します。`apply {hne}` と入力しましょう。"
  apply hne
  exact hsqrt

NewTactic push_cast
NewTheorem exists_rat_of_not_irrational

Conclusion "
### 紙に書くとき
> x + √2 が無理数なら主張は成り立つ。これが有理数の場合、x − √2 も有理数だと仮定すると、二つの差 2√2 が有理数になる。したがって √2 も有理数となり矛盾する。よって x − √2 は無理数である。

どちらの場合かを決めず、各場合に少なくとも一方が無理数になることを示しました。

**証明の道具を振り返ると**、`exists_rat_of_not_irrational` で「無理数ではない」を有理数の表示へ変え、`Irrational.ne_rat` で √2 の無理数性と衝突させました。`have` と `rcases` に分けて書けば、長い証明でも一段ずつ追えます。
"
