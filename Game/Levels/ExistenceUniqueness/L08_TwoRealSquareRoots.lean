import Game.Doc.EquivalenceSets


World "ExistenceUniqueness"
Level 8
Title "異なる二つの解がある方程式"

Introduction "
前の問題では、候補が一つも得られないことから「解がただ一つある」を否定しました。今回は `x ^ 2 = 1` を満たす候補が複数あることを使います。

一意性の主張によれば、どの解も最初に選んだ一つの値と等しくなります。異なる二つの解を考え、この性質とどう矛盾するか考えましょう。

**型指定の復習**：`(1 : ℝ)` は数字の `1` を実数として扱う指定で、`(-1 : ℝ)` も同様です。第3問で学んだ `(q : ℝ)` と同じ考え方です。`x : ℝ` と比べる式で型を明示していますが、Leanが型を推測できる場合は省略もできます。
"

/-- `x ^ 2 = 1` の実数解がただ一つある、という主張を否定してください。 -/
Statement : ¬ (∃! x : ℝ, x ^ 2 = 1) := by
  Hint (hidden := true) "符号が異なる数を平方にしてみましょう。一意性の仮定をそれぞれの解に適用すると、二つの値は同じ値と等しくなります。"
  intro h
  rcases h with ⟨x, hx, hu⟩
  Hint (hidden := true) (strict := true) "補助命題は証明と一緒に入力します。`have hplus : (1 : ℝ) ^ 2 = 1 := by norm_num` と書きましょう。完了すると名前の付いた事実を元のゴールで利用できます。"
  have hplus : (1 : ℝ) ^ 2 = 1 := by norm_num
  Hint (hidden := true) (strict := true) "次に必要な補助命題を証明します。`have hp : (1 : ℝ) = {x} := by apply {hu}; exact {hplus}` と入力しましょう。名前は自由に付けられます。"
  have hp : (1 : ℝ) = x := by apply hu; exact hplus
  Hint (hidden := true) (strict := true) "次に必要な補助命題を証明します。`have hminus : (-1 : ℝ) ^ 2 = 1 := by norm_num` と入力しましょう。名前は自由に付けられます。"
  have hminus : (-1 : ℝ) ^ 2 = 1 := by norm_num
  Hint (hidden := true) (strict := true) "次に必要な補助命題を証明します。`have hm : (-1 : ℝ) = {x} := by apply {hu}; exact {hminus}` と入力しましょう。名前は自由に付けられます。"
  have hm : (-1 : ℝ) = x := by apply hu; exact hminus
  Hint (hidden := true) "一意性から `1 = x` と `-1 = x` が得られました。異なる数が等しいという矛盾を示しましょう。"
  linarith only [hp, hm]

Conclusion "1と−1はどちらも解です。それぞれが解であることを先に `have ... := by norm_num` で示し、そのあとで一意性の仮定 `hu` を `apply` で使いました。

**ここで否定したのは「解の存在」ではなく「一意性」です。** 二つの異なる解があるため、ただ一つの解しかないという主張は成り立ちません。"
