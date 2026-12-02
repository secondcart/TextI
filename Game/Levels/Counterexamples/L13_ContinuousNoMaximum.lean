import Game.Doc.Counterexamples
import Game.Mathlib.RealContinuity


World "Counterexamples"
Level 13
Title "最大値をとらない連続関数"

Introduction "
### 連続関数の最大値
`f : ℝ → ℝ` は、実数を入力して実数を返す関数です。入力できる範囲は実数全体です。`Continuous f` は、入力をある点に近づけたときに出力もその点での値に近づく、という連続性を表します。

`fun x : ℝ => x` は、入力された実数 `x` をそのまま返す関数（恒等関数）を表します。高校数学の直感では、入力が少し変われば出力も同じだけ変わり、入力を a に近づけると出力も a に近づきます。連続性の厳密な定義は本ゲームの範囲外なので、ここではこの事実を既知の定理として使います。この関数の連続性は、Theorems タブにある `continuous_id` で示せます。

`∃ m : ℝ, ∀ x : ℝ, f x ≤ f m` は、どの入力 `x` の値も `f m` 以下となるような `m` がある、つまり `f` が最大値をとるという意味です。どの入力を選んでも、さらに大きな値が得られるような連続関数を考えてみましょう。
"

/-- 実数全体で定義された連続関数が、必ずしも最大値をとらないことを示してください。 -/
Statement :
    ¬ (∀ f : ℝ → ℝ, Continuous f → ∃ m : ℝ, ∀ x : ℝ, f x ≤ f m) := by
  intro h
  Hint (hidden := true) (strict := true) "入力と出力が同じになる恒等関数 `fun x : ℝ => x` を考えてみましょう。その連続性は `continuous_id` で示せます。補助命題は証明と一緒に入力します。`have hid : Continuous (fun x : ℝ => x) := by exact continuous_id` と書きましょう。完了すると名前の付いた事実を元のゴールで利用できます。"
  have hid : Continuous (fun x : ℝ => x) := by exact continuous_id
  Hint (hidden := true) (strict := true) "次に必要な補助命題を証明します。`have hmax : ∃ m : ℝ, ∀ x : ℝ, (fun t : ℝ => t) x ≤ (fun t : ℝ => t) m := by apply {h}; exact {hid}` と入力しましょう。名前は自由に付けられます。"
  have hmax : ∃ m : ℝ, ∀ x : ℝ, (fun t : ℝ => t) x ≤ (fun t : ℝ => t) m := by apply h; exact hid
  Hint (hidden := true) (strict := true) "仮定や定理から必要な情報を取り出します。例えば `rcases {hmax} with ⟨m, hm⟩` と入力しましょう。新しく付ける名前は自由です。"
  rcases hmax with ⟨m, hm⟩
  Hint (hidden := true) (strict := true) "最大となる入力 `{m}` があると仮定しました。`{m} + 1` を入力すれば、仮定 `{hm}` からどのような不等式が出るでしょうか。補助命題は証明と一緒に入力します。`have hbad : {m} + 1 ≤ {m} := by apply {hm}` と書きましょう。完了すると名前の付いた事実を元のゴールで利用できます。"
  have hbad : m + 1 ≤ m := by apply hm
  Hint (hidden := true) (strict := true) "現在のゴールと仮定を確認し、`linarith` で示しましょう。"
  linarith

NewTheorem continuous_id

Conclusion "恒等関数は実数全体で連続ですが、どの入力 `m` を選んでも `m + 1` というさらに大きい値が存在します。これは「閉区間のような範囲を指定しない連続関数は、必ず最大値をとるとは限らない」ことを示しています。

非空の閉区間での連続関数の最大値については別の定理が必要です。今回の反例は実数全体という定義域に関するもので、その定理を否定するものではありません。
"
