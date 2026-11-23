import Game.Levels.ContrapositionParity.L07_FourMultipleEven

World "ContrapositionParity"
Level 12
Title "4の倍数に関する命題の裏を調べる"

Introduction "
「4の倍数なら偶数」の**裏**は、「4の倍数でなければ、偶数ではない」です。第8問では**逆**が全ての整数について成り立つという主張を否定しました。今度は**裏**への反例を組み立てます。

反例には、4の倍数という条件を満たさず、偶数である整数を一つ使います。その整数を裏の成立を仮定した式に当てはめると、どんな矛盾が起きるでしょうか。
"

/-- すべての整数で「4の倍数でなければ偶数ではない」が成り立つという主張を否定してください。 -/
Statement : ¬ (∀ n : ℤ, ¬ MultipleOfFour n → ¬ IsEven n) := by
  Hint (hidden := true) "第8問で使った反例が、今回は裏の仮定を満たすか考えましょう。"
  intro h
  have h4 : ¬ MultipleOfFour 2 := by
    intro hm
    rcases hm with ⟨k, hk⟩
    omega
  have h2 : IsEven 2 := by
    unfold IsEven
    use 1
    norm_num
  Hint (hidden := true) "`{h4}` を使って全称命題をこの整数に適用すると、`{h2}` と両立しない結論が得られます。"
  exact h 2 h4 h2

Conclusion "2は4の倍数ではありませんが偶数です。逆と同じ整数が裏への反例にもなりました。逆と裏は互いに対偶なので、真偽はいつも一致します。"
