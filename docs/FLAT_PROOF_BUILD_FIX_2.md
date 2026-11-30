# Flat Proof ビルド修正候補 2

対象: 前回の `TextI_v4.36.0_FlatProof_build_fix.zip`。利用者が提供した `lake build` ログの4ファイルを対象にした限定修正。

- Induction 9: `hex` と `hprime` は既知の定理・帰納法の仮定から `have ... := 証明項` で得る。
- Induction 11: `hmul` は `Nat.mul_le_mul_left k hk` から直接得る。中間の値を `le_trans` と `refine` で指定する。
- ComprehensiveReview 5: `Eq.trans` と `refine` で途中式を指定する。
- ComprehensiveReview 6: `lt_of_lt_of_le` と `refine` で途中の値を指定する。
- 新規に使う定理には TheoremDoc / NewTheorem を追加。ヒントとクリア後の解説を更新。
- 他のレベル、命題、順番、依存関係は変更しない。既存の旧形式 obtain に対する linter.oldObtain 警告は今回の修正対象外。警告を隠す設定変更も行わない。

検証: `python3 scripts/check_curriculum.py` 成功（160問、平坦な模範解答）。Lean 4.36.0 によるビルドと実際のゲームでの動作確認は未実施。提供ログに含まれないエラーは未調査。

まず `lake build Game.Levels.Induction.L09_PrimeDivisor Game.Levels.Induction.L11_PowTwoGeSquare Game.Levels.ComprehensiveReview.L05_SixDvdSevenPow Game.Levels.ComprehensiveReview.L06_SumNaturalsBound` を実行し、続いて `lake build` を実行してください。
