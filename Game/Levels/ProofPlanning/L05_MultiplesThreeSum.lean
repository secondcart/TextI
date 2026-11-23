import Game.Doc.ProofPlanning

World "ProofPlanning"
Level 6
Title "3の倍数の和に必要な整数を探す"

Introduction "
### ゴールを定義に戻す
手が止まったら、まずゴールを定義の形で読みます。`3 ∣ a + b` を示すには、`a + b = 3 * m` を満たす整数 `m` が必要です。この形を目印に、どの仮定が使えそうかを確認します。

仮定 `ha` と `hb` から `a = 3 * k` と `b = 3 * l` を取り出せます。足し合わせて3をくくった形を考え、選んだ整数を `use` で渡しましょう。
"

/-- 二つの整数 `a` と `b` が3の倍数なら、その和も3の倍数であることを示してください。 -/
Statement (a b : ℤ)
    (ha : 3 ∣ a)
    (hb : 3 ∣ b) :
    3 ∣ a + b := by
  Hint "`rcases {ha} with ⟨k, hk⟩` で、`{a} = 3 * k` となる整数 `k` と等式を取り出しましょう。"
  rcases ha with ⟨k, hk⟩
  Hint "`rcases {hb} with ⟨l, hl⟩` で、`{b}` の仮定からも整数と等式を取り出しましょう。"
  rcases hb with ⟨l, hl⟩
  Hint "`{a} + {b}` は `3 * {k} + 3 * {l}` になります。3をくくると `3 * ({k} + {l})` なので、`use {k} + {l}` で整数を選びましょう。"
  use k + l
  Hint "`rw [{hk}, {hl}]` で残った等式の左辺に、二つの仮定を代入しましょう。"
  rw [hk, hl]
  Hint "両辺の式を `ring` で整理して、等しいことを確かめましょう。"
  ring

Conclusion "必要な式の形を先に読み取り、どの仮定を展開してどの整数を選ぶか決めました。"
