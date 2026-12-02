import Game.Doc.EquivalenceSets

World "ExistenceUniqueness"
Level 2
Title "ある命題が成り立つかで場合を分ける"

Introduction "
### どちらの場合も同じ結論を示す
`hP : P → E` は、`P` が成り立つときに `E` が成り立つという仮定です。`hnP : ¬ P → E` は、`P` が成り立たないときにも `E` が成り立つという仮定です。

`by_cases hp : P` と書くと、`hp : P` を使える場合と、`hp : ¬ P` を使える場合の二つにゴールが分かれます。どの命題 `P` についても `P ∨ ¬ P` が成り立つという排中律を用いるので、この二つの場合で全体を尽くします。同じ名前 `hp` でも、どちらのゴールかによって仮定の内容が変わります。
"

/-- `P` が成り立つ場合も成り立たない場合も `E` が成り立つとき、`E` を示してください。 -/
Statement (P E : Prop)
    (hP : P → E)
    (hnP : ¬ P → E) : E := by
  Hint (strict := true) "`by_cases hp : {P}` を実行して、`{P}` の真偽で場合を分けましょう。"
  by_cases hp : P
  Hint "この場合は `{hp} : {P}` があります。`apply {hP}` でゴールを `{P}` に変え、`exact {hp}` で閉じましょう。"
  apply hP
  exact hp
  Hint "こちらの場合は `{hp} : ¬ {P}` が使えます。`apply {hnP}` でゴールを `¬ {P}` に変え、`exact {hp}` で閉じましょう。"
  apply hnP
  exact hp

NewTactic by_cases

Conclusion "命題が成り立つ場合と成り立たない場合の両方で、同じ結論を示しました。

ここでは `apply hP` のあと `exact hp` と、二段階に分けて書きました。慣れてきたら `exact hP hp` のように一行でも書けますが、まずはゴールの変化を確かめましょう。

### 次の問題への準備：偶奇によって証人を選ぶ
任意の整数 n について、n または n+1 のうち偶数になる数 m が存在することを紙で証明してください。

確認：n=2k なら m=n を選びます。n=2k+1 なら m=n+1=2(k+1) を選びます。どちらの場合も m は偶数です。n ごとに証人を選んでよい点が重要です。これは具体的に偶奇を調べられる例です。
"
