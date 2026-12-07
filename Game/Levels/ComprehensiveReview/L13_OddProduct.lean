import Game.Doc.ProofPlanning

World "ComprehensiveReview"
Level 13
Title "奇数どうしの積が奇数であることを示す"

Introduction "
### 奇数どうしの積
`ha : IsOdd a` と `hb : IsOdd b` は、整数 `a` と `b` がそれぞれ奇数であることを表します。奇数とは、ある整数を2倍して1を足した形で書ける整数です。この定義に従って、積 `a * b` も奇数になることを示しましょう。

第4回や第5回の奇数の証明を思い出し、仮定からどんな情報を取り出せるか、結論にはどんな整数を見つける必要があるか考えましょう。
"

/-- 奇数の整数 `a` と `b` の積が奇数であることを示してください。 -/
Statement (a b : ℤ) (ha : IsOdd a) (hb : IsOdd b) : IsOdd (a * b) := by
  Hint (hidden := true) (strict := true) "二つの仮定を奇数の定義に戻すと、それぞれを2の倍数に1を足した形で表せます。二つの式を掛けた形を考えましょう。"
  rcases ha with ⟨m, hm⟩
  rcases hb with ⟨n, hn⟩
  unfold IsOdd
  Hint (hidden := true) (strict := true) "仮定から得た二つの式を掛けて展開すると、定数の1を除く各項は2でくくれます。くくったあとに残る式を `use` で指定しましょう。"
  use 2 * m * n + m + n
  rw [hm, hn]
  ring

Conclusion "
奇数の定義を二つの仮定から使い、積を2の倍数に1を足した形に表しました。次の問題では第5回で証明した逆方向の定理を、三つの整数の積に応用します。
"
