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

この問題では `exists_rat_of_not_irrational` を使います。「実数 `t` が無理数でなければ、ある有理数 `p` を使って `t = (p : ℝ)` と表せる」という定理です。否定の仮定 `hsum` があるなら、既習の `apply exists_rat_of_not_irrational at hsum` でその仮定を有理数の存在に変えられます。`rcases` で有理数と等式を取り出しましょう。`have` で別の仮定を作る方法も使えます。さらに `Irrational.ne_rat` は「無理数はどの有理数とも等しくない」ことを表します。

`push_cast` は、有理数の式 `(p - q) / 2` を実数に直したとき、足し算・引き算・割り算を実数側へ移して計算しやすくします。これらは証明の途中で必要になったらヒントを確認してください。

### 証人を選ぶ場合分けと、選言を示す場合分け
前の問題では、整数の偶奇に応じて n または n+1 という具体的な偶数を選べました。今回は、どちらが無理数かを必ずしも決定せずに、少なくとも一方が無理数であることを証明します。両方が有理数なら、その差も有理数です。差を計算すると何になりますか。その差が有理数であるなら、√2 について何が従うでしょうか。

### 途中でヒントが出ないとき
証明の手順や仮定の状態によって、途中のヒントが一致しないことがあります。二つの等式 `hp : x + Real.sqrt 2 = (p : ℝ)` と `hq : x - Real.sqrt 2 = (q : ℝ)` が得られたら、次の補助命題を証明することを目指しましょう。

```lean
have hsqrt : Real.sqrt 2 = (((p - q) / 2 : ℚ) : ℝ) := by push_cast; linarith only [hp, hq]
```

差は `p + q` ではなく `p - q` です。`(p - q) / 2 : ℚ` で有理数として計算し、外側の `: ℝ` で実数に移します。仮定名が異なるときは読み替えてください。さらに `Irrational.ne_rat` と `irrational_sqrt_two_custom` を使えば、この等式と矛盾する不等式を得られます。
"

/-- `x + Real.sqrt 2` と `x - Real.sqrt 2` の少なくとも一方が無理数であることを示してください。 -/
Statement (x : ℝ) :
    Irrational (x + Real.sqrt 2) ∨
    Irrational (x - Real.sqrt 2) := by
  Hint (strict := true) "左側が無理数かどうかを `by_cases hsum : Irrational ({x} + Real.sqrt 2)` で場合分けしましょう。"
  by_cases hsum : Irrational (x + Real.sqrt 2)
  Hint (strict := true) "左側が無理数である場合です。`left` で選言の左側をゴールにしましょう。"
  left
  Hint "ゴールは仮定 `{hsum}` と同じです。`exact {hsum}` でこの場合を終えましょう。"
  exact hsum
  Hint (strict := true) "今度は左側が無理数ではない場合です。`apply exists_rat_of_not_irrational at {hsum}` で有理数の存在に変えましょう。先に `right` を使う方法でも構いません。"
  Branch
    right
    Hint (strict := true) "右側を示すために、無理数ではないと仮定して矛盾を導きます。`by_contra hdiff` と入力しましょう。"
    by_contra hdiff
    Branch
      apply exists_rat_of_not_irrational at hsum
      Hint (strict := true) "右側についても `apply exists_rat_of_not_irrational at {hdiff}` を実行しましょう。二つの有理数の存在が得られます。"
      apply exists_rat_of_not_irrational at hdiff
    Hint (strict := true) "二つの数が無理数ではないという仮定があります。`apply exists_rat_of_not_irrational at {hsum}` で左側の有理数表示を得られます。元の仮定を残すなら `have hp_exists : ∃ p : ℚ, {x} + Real.sqrt 2 = (p : ℝ) := by apply exists_rat_of_not_irrational; exact {hsum}` としても構いません。"
    have hp_exists : ∃ p : ℚ, x + Real.sqrt 2 = (p : ℝ) := by apply exists_rat_of_not_irrational; exact hsum
    Hint (strict := true) "補助命題 `{hp_exists}` から `rcases {hp_exists} with ⟨p, hp⟩` で有理数と等式を取り出しましょう。"
    rcases hp_exists with ⟨p, hp⟩
    Hint (strict := true) "右側も有理数として表せます。`have hq_exists : ∃ q : ℚ, {x} - Real.sqrt 2 = (q : ℝ) := by apply exists_rat_of_not_irrational; exact {hdiff}` と入力しましょう。"
    have hq_exists : ∃ q : ℚ, x - Real.sqrt 2 = (q : ℝ) := by apply exists_rat_of_not_irrational; exact hdiff
    Hint (strict := true) "次に `rcases {hq_exists} with ⟨q, hq⟩` で右側の有理数と等式を取り出します。"
    rcases hq_exists with ⟨q, hq⟩
    Hint (strict := true) "元の否定の仮定を残したまま、二つの等式を引きます。`have hsqrt : Real.sqrt 2 = ((({p} - {q}) / 2 : ℚ) : ℝ) := by push_cast; linarith only [{hp}, {hq}]` と入力しましょう。"
    have hsqrt : Real.sqrt 2 = (((p - q) / 2 : ℚ) : ℝ) := by push_cast; linarith only [hp, hq]
    Hint (strict := true) "√2 の有理数表示 `{hsqrt}` と矛盾する事実を作ります。`have hne : Real.sqrt 2 ≠ ((({p} - {q}) / 2 : ℚ) : ℝ) := by apply Irrational.ne_rat; exact irrational_sqrt_two_custom` と入力しましょう。"
    have hne : Real.sqrt 2 ≠ (((p - q) / 2 : ℚ) : ℝ) := by apply Irrational.ne_rat; exact irrational_sqrt_two_custom
    Hint (strict := true) "矛盾を示すため、`apply {hne}` で √2 の有理数表示をゴールにします。"
    apply hne
    Hint "既に得た等式 `{hsqrt}` が使えます。`exact {hsqrt}` と入力して矛盾を完成させましょう。"
    exact hsqrt
  apply exists_rat_of_not_irrational at hsum
  Hint (strict := true) "左側は有理数で表せると分かりました。`right` で右側が無理数であることを示すゴールにしましょう。"
  right
  Hint (strict := true) "右側も無理数ではないと仮定します。`by_contra hdiff` と入力し、矛盾を導きましょう。"
  by_contra hdiff
  Hint (strict := true) "`apply exists_rat_of_not_irrational at {hdiff}` で右側の有理数表示を得ましょう。"
  apply exists_rat_of_not_irrational at hdiff
  Hint (strict := true) "二つの存在命題があります。まず `rcases {hsum} with ⟨p, hp⟩` で左側の有理数と等式を取り出しましょう。"
  rcases hsum with ⟨p, hp⟩
  Hint (strict := true) "続いて `rcases {hdiff} with ⟨q, hq⟩` で右側の有理数と等式を取り出しましょう。"
  rcases hdiff with ⟨q, hq⟩
  Hint (strict := true) "二つの等式の差は 2√2 です。有理数の差を2で割ると √2 が得られます。`have hsqrt : Real.sqrt 2 = ((({p} - {q}) / 2 : ℚ) : ℝ) := by push_cast; linarith only [{hp}, {hq}]` と一行で入力しましょう。`push_cast` は型変換を式の内側へ移し、`linarith` は実数の等式を整理します。"
  have hsqrt : Real.sqrt 2 = (((p - q) / 2 : ℚ) : ℝ) := by push_cast; linarith only [hp, hq]
  Hint (strict := true) "第6回で証明した √2 の無理数性を使い、`{hsqrt}` と矛盾する不等式を作ります。`have hne : Real.sqrt 2 ≠ ((({p} - {q}) / 2 : ℚ) : ℝ) := by apply Irrational.ne_rat; exact irrational_sqrt_two_custom` と入力しましょう。"
  have hne : Real.sqrt 2 ≠ (((p - q) / 2 : ℚ) : ℝ) := by apply Irrational.ne_rat; exact irrational_sqrt_two_custom
  Hint (strict := true) "`apply {hne}` でゴール False を、矛盾する等式を示すゴールに変えましょう。"
  apply hne
  Hint (strict := true) "その等式は `{hsqrt}` です。`exact {hsqrt}` で証明を終えましょう。"
  exact hsqrt

NewTactic push_cast
NewTheorem exists_rat_of_not_irrational

Conclusion "
### 紙に書くとき
> x + √2 が無理数なら主張は成り立つ。これが有理数の場合、x − √2 も有理数だと仮定すると、二つの差 2√2 が有理数になる。したがって √2 も有理数となり矛盾する。よって x − √2 は無理数である。

どちらの場合かを決めず、各場合に少なくとも一方が無理数になることを示しました。

**証明の道具を振り返ると**、`exists_rat_of_not_irrational` で「無理数ではない」を有理数の表示へ変え、`Irrational.ne_rat` で √2 の無理数性と衝突させました。`apply ... at` で仮定を有理数の存在に変え、`rcases` で証人と等式を取り出しました。元の仮定を残す `have` の方法でも証明できます。

### 別解：元の仮定を残す方法
```lean
by_cases hsum : Irrational (x + Real.sqrt 2)
left
exact hsum
right
by_contra hdiff
have hp_exists : ∃ p : ℚ, x + Real.sqrt 2 = (p : ℝ) := by apply exists_rat_of_not_irrational; exact hsum
rcases hp_exists with ⟨p, hp⟩
have hq_exists : ∃ q : ℚ, x - Real.sqrt 2 = (q : ℝ) := by apply exists_rat_of_not_irrational; exact hdiff
rcases hq_exists with ⟨q, hq⟩
have hsqrt : Real.sqrt 2 = (((p - q) / 2 : ℚ) : ℝ) := by push_cast; linarith only [hp, hq]
have hne : Real.sqrt 2 ≠ (((p - q) / 2 : ℚ) : ℝ) := by apply Irrational.ne_rat; exact irrational_sqrt_two_custom
apply hne
exact hsqrt
```

どちらも同じ数学的な証明です。`apply ... at` は仮定を書き換え、`have` は元の仮定を残して別の事実を加えます。
"
