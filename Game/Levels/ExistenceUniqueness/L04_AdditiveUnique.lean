import Game.Doc.EquivalenceSets

-- Flat Proof: allow one-step auxiliary goals in both Statement and Runner.
set_option linter.oldObtain false

World "ExistenceUniqueness"
Level 4
Title "足して0になる実数はただ一つ"

Introduction "
### 存在と一意性を示す
`∃! x : ℝ, x + a = 0` は、与えられた実数 `a` に対して、足すと0になる実数 `x` がただ一つ存在するという意味です。今回が `∃!` の最初の練習です。`∃! x, P x` を示すには、次の二つが必要です。

1. **存在**：選んだ `x` が条件 `P x` を満たす。
2. **一意性**：条件を満たす任意の `y` について `y = x` を示す。

`refine ⟨候補, 存在の証明, ?_⟩` と書くと、候補と存在の証明を先に渡し、`?_` の部分だけを新しいゴールとして残せます。今回は `-a` を候補にします。

### 候補と任意の別解
最初に自分で選ぶ数が候補です。その条件を確認した後に任意の y を取る段階では、自分で候補をもう一つ選ぶのではなく、条件を満たす任意の解を受け取ります。
"

/-- `x + a = 0` を満たす実数 `x` がただ一つ存在することを示してください。 -/
Statement (a : ℝ) :
    ∃! x : ℝ, x + a = 0 := by
  Hint (hidden := true) "数直線で `a` から0へ戻るには、どちら向きにどれだけ移動するでしょうか。その移動を、`a` に足す数で表してみましょう。"
  Hint (hidden := true) "まず `-a + a = 0` を `ring` で確かめ、証明に `h` という名前を付けましょう。"
  obtain h : -a + a = 0
  ring
  Hint "`refine ⟨-a, h, ?_⟩` で存在の部分を示し、残った一意性のゴールを考えましょう。"
  refine ⟨-a, h, ?_⟩
  Hint (hidden := true) "`intro y hy` で任意の別の解 `y` と `hy : y + a = 0` を導入します。"
  intro y hy
  Hint (hidden := true) "仮定 `{hy}` にある等式の両辺から `a` を引くと、`{y}` の値がわかります。ゴールとの関係を見比べてみましょう。"
  linarith

NewTactic refine

Conclusion "**存在**：`-a + a = 0` を `ring` で確かめ、候補 `-a` が解であると示しました。

**一意性**：任意の別の解 `y` が `y + a = 0` を満たすなら `y = -a` です。`refine` の `?_` は、まさにこの一意性を証明するために残したゴールです。"
