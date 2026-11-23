import Game.Doc.ContradictionIrrationality

World "ContradictionIrrationality"
Level 10
Title "最小の正の実数は存在しない"

Introduction "
### 最小であるとは
ある数 `m` が最小の正の実数であるためには、`m` 自身が正で、どの正の実数 `x` についても `m ≤ x` が成り立つ必要があります。`∀ x : ℝ, 0 < x → m ≤ x` が後半の条件を表しています。

ゴールの先頭の `¬` は、この二つの条件を満たす `m` が存在するという命題全体を否定します。第2問では最大の整数があるという仮定から矛盾を示しました。ここでは最小の正の実数があると仮定し、正の範囲で矛盾が生じることを考えましょう。
"

/-- 最小の正の実数が存在しないことを示してください。 -/
Statement :
    ¬ ∃ m : ℝ,
      0 < m ∧
      ∀ x : ℝ, 0 < x → m ≤ x := by
  intro h
  rcases h with ⟨m, hm⟩
  rcases hm with ⟨mpos, mx⟩
  Hint (hidden := true) "数直線で、0と `{m}` の間に入る数を考えましょう。その数が正であるとわかれば、仮定 `{mx}` を使えます。"
  have hm2 : 0 < m / 2 := by linarith only [mpos]
  Hint "`apply {mx} at {hm2}` と入力しましょう。`apply … at …` はゴールを変える代わりに、指定した仮定に定理を適用します。ここでは `{hm2}` が `0 < {m} / 2` から `{m} ≤ {m} / 2` に置き換わります。"
  apply mx at hm2
  Hint (hidden := true) "同じ `{m}` について、正であるという仮定と、自分の半分以下だという仮定が両立するかを `linarith` で調べましょう。"
  linarith only [mpos, hm2]

Conclusion "最小と仮定した正の実数より小さい正の数を見つけたので、最小の正の実数は存在しないと示せました。"
