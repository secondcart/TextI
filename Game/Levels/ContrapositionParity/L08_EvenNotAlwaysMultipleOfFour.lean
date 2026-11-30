import Game.Levels.ContrapositionParity.L07_FourMultipleEven

-- Flat Proof: allow one-step auxiliary goals in both Statement and Runner.
set_option linter.oldObtain false

World "ContrapositionParity"
Level 8
Title "偶数でも4の倍数とは限らない"

Introduction "
### 逆向きの含意を反例で調べる
前の問題で「4の倍数なら偶数」を示しました。`P` を「4の倍数である」、`Q` を「偶数である」と置くと、次の四つを比べられます。

| 種類 | 形 | すべての整数についての主張 | 真偽 |
|---|---|---|---|
| 元の命題 | `P → Q` | 4の倍数なら偶数 | 真 |
| 逆 | `Q → P` | 偶数なら4の倍数 | 偽 |
| 裏 | `¬ P → ¬ Q` | 4の倍数でなければ偶数でない | 偽 |
| 対偶 | `¬ Q → ¬ P` | 偶数でなければ4の倍数でない | 真 |

元の命題と対偶は、互いに対偶の関係にあるので真偽が一致します。同じ理由で、逆と裏の真偽も一致します。2は偶数で4の倍数ではないので、逆と裏の両方への反例です。

今度のゴールは、逆がすべての整数について成立するという主張を否定することです。`2` は `2 * 1` と書ける偶数です。この数を反例に選び、すべての偶数が4の倍数だと仮定した場合に起こる矛盾を示しましょう。
"

/-- すべての偶数が4の倍数であるという主張を、`2` を使って否定してください。 -/
Statement :
    ¬ (∀ n : ℤ,
        IsEven n → MultipleOfFour n) := by
  Hint "`intro h` で、すべての偶数が4の倍数だと仮定しましょう。ゴールは `False` です。"
  intro h
  Hint "`2` を仮定 `{h}` に当てはめるには、まず `2` が偶数であることを示す必要があります。次の `obtain` では、その証明に `h2` と名前を付けます。各タクティクを1行ずつ入力し、ゴールの変化を確認しましょう。

```lean
obtain h2 : IsEven 2
unfold IsEven
use 1
norm_num
```"
  obtain h2 : IsEven 2
  unfold IsEven
  use 1
  norm_num
  Hint "仮定 `{h}` は任意の整数についての含意です。`obtain h4 : MultipleOfFour 2` で補助命題を作り、`apply {h}` と `exact {h2}` を順に使いましょう。"
  obtain h4 : MultipleOfFour 2
  apply h
  exact h2
  Hint "`rcases {h4} with ⟨k, hk⟩` で、整数 `k` と、`2 = 4 * k` という等式 `hk` を取り出しましょう。"
  rcases h4 with ⟨k, hk⟩
  Hint "`{k}` は整数です。0以下なら `4 * {k}` は0以下、1以上なら4以上です。`{hk}` はどちらの場合も成り立たないので、`omega` で矛盾を示しましょう。"
  omega

Conclusion "2は `2 = 2 * 1` と書けるので偶数ですが、`2 = 4 * k` を満たす整数 `k` はありません。この一つの反例で、逆の全称命題を否定できました。`apply h` は、全称命題を具体的な数2に当てはめる操作として使っています。"
