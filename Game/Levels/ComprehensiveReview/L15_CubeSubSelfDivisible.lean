import Game.Levels.ParityInequalitiesSets
import Game.Doc.ProofPlanning
import Game.Levels.ComprehensiveReview.L08_ThreeDvdCubeSubSelf


/--
**Leanでの定理名：** `six_dvd_cube_sub_self`

### 数学的な意味

どの整数 `n` についても、`n ^ 3 - n` は6の倍数です。

### 使用例

整数 n に対しゴールが `(6 : ℤ) ∣ n ^ 3 - n` のとき、次のように書けます。

```lean
exact six_dvd_cube_sub_self n
```

ゴールが閉じます。

変数や仮定の名前は例です。実際のゴールに合わせて読み替えてください。
-/
TheoremDoc six_dvd_cube_sub_self as "整数の立方から元の数を引くと6の倍数（six_dvd_cube_sub_self）"

World "ComprehensiveReview"
Level 15
Title "立方から元の数を引くと6の倍数になる"

Introduction "任意の整数 n について、差 n³−n が6の倍数であることを示します。因数分解、整除、余りによる場合分けなど、これまでの結果から使えそうなものを選びましょう。第9問の反例にも注意し、必要な根拠を一つずつ示してください。"

/-- 任意の整数 `n` について、`n ^ 3 - n` が6の倍数であることを示してください。 -/
Statement six_dvd_cube_sub_self (n : ℤ) : (6 : ℤ) ∣ n ^ 3 - n := by
  Hint (hidden := true) (strict := true) "6の倍数を示すために2の倍数と3の倍数を別々に示せないでしょうか。"
  Hint (hidden := true) (strict := true) "連続する整数の積に関する第4回の定理が使えます。"
  Hint (hidden := true) (strict := true) "`rcases consecutive_product_even {n} with ⟨k, hk⟩` で証人を取り出せます。"
  rcases consecutive_product_even n with ⟨k, hk⟩
  Hint (hidden := true) (strict := true) "n³−n を、連続する整数の積を含む形に因数分解しましょう。"
  Hint (hidden := true) (strict := true) "`have hfactor : {n} ^ 3 - {n} = ({n} * ({n} + 1)) * ({n} - 1) := by ring` と書けます。"
  have hfactor : n ^ 3 - n = (n * (n + 1)) * (n - 1) := by ring
  Hint (hidden := true) (strict := true) "偶数の証人を使うと、立方と元の数の差は2の何倍でしょうか。"
  Hint (hidden := true) (strict := true) "`have heq : {n} ^ 3 - {n} = 2 * ({k} * ({n} - 1)) := by rw [{hfactor}, {hk}]; ring` と書けます。"
  have heq : n ^ 3 - n = 2 * (k * (n - 1)) := by rw [hfactor, hk]; ring
  Hint (hidden := true) (strict := true) "今の等式から整除の証明を構成しましょう。"
  Hint (hidden := true) (strict := true) "`have htwo : (2 : ℤ) ∣ {n} ^ 3 - {n} := by exact ⟨{k} * ({n} - 1), {heq}⟩` と書けます。"
  have htwo : (2 : ℤ) ∣ n ^ 3 - n := by exact ⟨k * (n - 1), heq⟩
  Hint (hidden := true) (strict := true) "3の倍数であることは既に第8問で証明しました。どの定理を使いますか。"
  Hint (hidden := true) (strict := true) "`have hthree : (3 : ℤ) ∣ {n} ^ 3 - {n} := by exact three_dvd_cube_sub_self {n}` と書けます。"
  have hthree : (3 : ℤ) ∣ n ^ 3 - n := by exact three_dvd_cube_sub_self n
  Hint (hidden := true) (strict := true) "3の倍数だという証明から、3を掛ける整数を取り出します。その整数が偶数か奇数かで分け、奇数の場合は元の積が偶数だという事実と両立するか確かめましょう。"
  rcases hthree with ⟨q, hq⟩
  rcases Int.even_or_odd' q with ⟨r, heven | hodd⟩
  use r
  rw [hq, heven]
  ring
  Hint (hidden := true) (strict := true) "q が奇数の場合を考えています。2の倍数であるという仮定 `{htwo}` から2による整除の証人を取り出し、`{hq}` と `{hodd}` を使って等式を書き換えましょう。"
  rcases htwo with ⟨s, hs⟩
  rw [hq, hodd] at hs
  Hint (hidden := true) (strict := true) "書き換えた等式 `{hs}` では、奇数と偶数が等しくなっています。これは矛盾なので、`omega` でこの場合のゴールを閉じましょう。"
  omega

Conclusion "式を因数分解して第4回の結果を利用し、2の倍数であることを示しました。3の倍数であることは第8問の名前付き定理を再利用しました。

最後に n³−n=3q と書くと、左辺は偶数です。q が奇数なら3q も奇数となって矛盾するため、q=2r となる整数 r が存在します。したがって n³−n=6r であり、r が n³−n の6による整除を示す証人です。2と3が互いに素であることを使う別解もあります。
"
