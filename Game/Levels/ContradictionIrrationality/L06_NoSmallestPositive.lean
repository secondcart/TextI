import Game.Doc.ContradictionIrrationality


World "ContradictionIrrationality"
Level 10
Title "最小の正の実数は存在しない"

Introduction "
### 最小であるとは
ある数 `m` が最小の正の実数であるためには、`m` 自身が正で、どの正の実数 `x` についても `m ≤ x` が成り立つ必要があります。`∀ x : ℝ, 0 < x → m ≤ x` が後半の条件を表しています。

ゴールの先頭の `¬` は、この二つの条件を満たす `m` が存在するという命題全体を否定します。

正の実数 `m` が与えられたとき、`0` と `m` の間に別の正の実数を見つけられるでしょうか。これまでに学んだ量化記号の否定や、矛盾を導く考え方を使って、証明の方針を考えてみましょう。解き方は一つとは限りません。
"

/-- 最小の正の実数が存在しないことを示してください。 -/
Statement :
    ¬ ∃ m : ℝ,
      0 < m ∧
      ∀ x : ℝ, 0 < x → m ≤ x := by
  intro h
  rcases h with ⟨m, hm⟩
  rcases hm with ⟨mpos, mx⟩
  Hint (hidden := true) (strict := true) "数直線で、0と `{m}` の間に入る数を考えましょう。その数が正であるとわかれば、仮定 `{mx}` を使えます。補助命題は証明と一緒に入力します。`have hm2 : 0 < {m} / 2 := by linarith only [{mpos}]` と書きましょう。完了すると名前の付いた事実を元のゴールで利用できます。"
  have hm2 : 0 < m / 2 := by linarith only [mpos]
  Hint "`apply {mx} at {hm2}` と入力しましょう。普通の `apply` はゴールに作用しますが、`apply … at …` は指定した仮定に作用します。今ある `{hm2} : 0 < {m}/2` から、`{hm2} : {m} ≤ {m}/2` が得られます。"
  apply mx at hm2
  Hint (hidden := true) "同じ `{m}` について、正であるという仮定と、自分の半分以下だという仮定が両立するかを `linarith` で調べましょう。"
  linarith only [mpos, hm2]

Conclusion "
### 紙の証明
正の実数 `m` を一つ取ると、`m / 2` も正であり、しかも `m / 2 < m` です。したがって、どの正の実数にも、それより小さい正の実数が存在します。よって最小の正の実数は存在しません。

### 証明方法A：否定を変形して示す
`push Not` を使うと、元の命題は「任意の正の実数 `m` に対し、`0 < x < m` を満たす実数 `x` が存在する」という形になります。そこで `x = m / 2` を選びます。

```lean
push Not
intro m h
use m / 2
constructor
linarith
linarith
```

`use m / 2` は、存在することを示したい実数を具体的に選ぶ操作です。`constructor` の後は、`0 < m / 2` と `m / 2 < m` をそれぞれ確認します。

### 証明方法B：矛盾を導く（このステージの模範証明）
最小の正の実数 `m` があると仮定します。`m / 2` は正ですから、最小性により `m ≤ m / 2` のはずですが、`m > 0` と矛盾します。

```lean
intro h
rcases h with ⟨m, hm⟩
rcases hm with ⟨mpos, mx⟩
have hm2 : 0 < m / 2 := by linarith only [mpos]
apply mx at hm2
linarith only [mpos, hm2]
```

`apply mx at hm2` は、正の実数について成り立つ最小性の仮定 `mx` を、すでに示した `hm2 : 0 < m / 2` に適用する操作です。

どちらも、正の実数 `m` に対して `m / 2` を考える、同じ数学的な発想に基づいています。証明の進め方は異なっても、どちらも正しい証明です。
"
