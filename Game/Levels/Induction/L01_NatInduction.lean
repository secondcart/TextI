import Game.Doc.Induction

set_option tactic.hygienic true

World "Induction"
Level 1
Title "帰納法の最初の一歩：0 + n = n"

Introduction "
### 数学的帰納法の基本
すべての自然数 `n` に対して主張 `P n` を示すには、(1) `P 0` が成り立つこと（**基底**）、(2) `P k` が成り立つと仮定すれば `P (k + 1)` も成り立つこと（**帰納段階**）を示します。

帰納法の仮定は、すべての自然数について結論が真だと仮定することではありません。任意の k に対して P k から P (k+1) を導く含意を示すための仮定です。基底があって初めて全体の証明が成立します。

この導入練習では自動計算タクティクを制限し、帰納法の手順を追います。後の演習では目的に応じて自動化を使えます。

Lean の `induction n` は、この二つを別々のゴールにします。帰納段階では `rename_i k ih` と書くと、対象の自然数を `k`、`P k` という帰納法の仮定を `ih` と名付けられます。`Nat.succ k` は `k + 1` と同じ意味です。

### 今回の等式
自然数の足し算は、右の数について順に定義できます。`a + 0 = a`、`a + (k + 1) = (a + k) + 1` です。この後者を表す定理 `Nat.add_succ` を使い、`ih : 0 + k = k` から `0 + (k + 1) = k + 1` を示しましょう。
"

/-- どの自然数 `n` についても `0 + n = n` と示してください。 -/
Statement (n : ℕ) : 0 + n = n := by
  Hint "`induction {n}` で、`{n} = 0` の場合と `{n} = k + 1` の場合に分けましょう。"
  induction n
  Hint "基底は `n = 0` の場合です。`0 + 0 = 0` を `rfl` で確かめましょう。"
  rfl
  Hint "帰納段階の変数や仮定が自動名のままなら、`rename_i k ih` で名前を付けましょう。既に名前を付けた場合はこの操作は不要です。以下の名前は実際に付けた名前に合わせてください。今のゴールは `0 + (k + 1) = k + 1`、帰納法の仮定 `ih` は `0 + k = k` です。`rw [Nat.add_succ, ih]` で左辺を順に書き換えましょう。"
  rename_i k ih
  rw [Nat.add_succ, ih]

NewTactic induction rename_i
DisabledTactic omega linarith nlinarith ring norm_num
NewTheorem Nat.add_succ congrArg
NewDefinition Nat.succ

Conclusion "
基底では `0 + 0 = 0` を `rfl` で確かめました。帰納段階では、`Nat.add_succ` で `0 + (k + 1)` を `(0 + k) + 1` に変え、帰納法の仮定 `ih : 0 + k = k` で書き換えました。

この二つが揃ったので、任意の自然数について `0 + n = n` を証明できました。ここでは自動化の `omega` ではなく、**帰納法の仮定を使った一手**が見えることを大切にしています。


### 理解の確認
コードを見ずに基底の等式、帰納法の仮定、帰納段階のゴールを書き、どの行が帰納法の仮定を使うのかを説明しましょう。
"
