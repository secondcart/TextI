import Game.Levels.ContrapositionParity.L07_FourMultipleEven

World "ContrapositionParity"
Level 12
Title "4の倍数に関する命題の裏を調べる"

Introduction "
「4の倍数なら偶数」の**裏**は、「4の倍数でなければ、偶数ではない」です。第8問では**逆**が全ての整数について成り立つという主張を否定しました。今度は**裏**への反例を組み立てます。

第3回で学んだ `push Not` を使うと、「裏がすべての整数について成り立つわけではない」を、反例が存在する形に直せます。反例には、4の倍数ではないのに偶数である整数を一つ選びます。第8問の反例を思い出しましょう。
"

/-- すべての整数で「4の倍数でなければ偶数ではない」が成り立つという主張を否定してください。 -/
Statement : ¬ (∀ n : ℤ, ¬ MultipleOfFour n → ¬ IsEven n) := by
  Hint (hidden := true) "まず `push Not` で否定を内側に移し、「ある整数が4の倍数ではなく、しかも偶数である」という形に直しましょう。"
  push Not
  Hint (hidden := true) "第8問で使った反例 `2` を指定しましょう。"
  use 2
  Hint (hidden := true) "`2` が4の倍数ではないことと、偶数であることの両方を示します。`constructor` で二つに分けましょう。"
  constructor
  · Hint (hidden := true) "`¬ MultipleOfFour 2` を示すには、4の倍数だと仮定して `2 = 4 * k` という不可能な等式を取り出します。"
    intro hm
    rcases hm with ⟨k, hk⟩
    omega
  · Hint (hidden := true) "2は `2 * 1` と書けます。偶数の定義を展開し、証人1を選びましょう。"
    unfold IsEven
    use 1
    norm_num

Conclusion "`push Not` で裏の否定を `∃ n : ℤ, ¬ MultipleOfFour n ∧ IsEven n` という反例の存在に直しました。`n = 2` を選ぶと、2は4の倍数ではない一方で偶数です。逆と裏は互いに対偶なので、真偽はいつも一致します。別の証明法として、裏の全称命題を仮定し、2に当てはめて矛盾を導くこともできます。"
