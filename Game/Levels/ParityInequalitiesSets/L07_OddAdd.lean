import Game.Doc.ParityInequalitiesSets

World "ParityInequalitiesSets"
Level 8
Title "奇数どうしの和は偶数"

Introduction "
### 奇数の定義を読む
奇数とは、ある整数を2倍して1を足した数です。例えば `7 = 2 * 3 + 1` なので、7は奇数です。Lean では整数 `n` が奇数であることを次のように定義します。

```lean
def IsOdd (n : ℤ) : Prop :=
  ∃ k : ℤ, n = 2 * k + 1
```

### 和を偶数の形で表す
仮定 `ha` と `hb` により、`a` と `b` はどちらも奇数です。ゴールの `IsEven (a + b)` を示すには、`a + b` を2倍の形で表せば十分です。第1問の偶数どうしの和を思い出し、二つの仮定からどんな整数を作ればよいか考えましょう。
"

/-- 二つの奇数 `a` と `b` の和が偶数であることを示してください。 -/
Statement (a b : ℤ) (ha : IsOdd a) (hb : IsOdd b) : IsEven (a + b) := by
  rcases ha with ⟨m, hm⟩
  rcases hb with ⟨n, hn⟩
  unfold IsEven
  Hint (hidden := true) "`a` と `b` を仮定から得た形に置き換えると、`+ 1` が二つ現れます。この二つの1を合わせてから和全体を2でくくると、2に何を掛ける形になりますか。"
  use m + n + 1
  rw [hm]
  rw [hn]
  ring


Conclusion "奇数の定義から、二つの奇数の和を2倍の形に表せました。"
