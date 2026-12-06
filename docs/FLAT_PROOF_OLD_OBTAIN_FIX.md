> 履歴資料：この対応は `STANDARD_HAVE_MIGRATION.md` の修正で撤回しました。現在の教材は旧形式の obtain を模範解答に使用せず、oldObtain の無効化にも依存しません。

# Flat Proof: oldObtain 警告の修正

基準: TextI_v4.36.0_FlatProof_L10_fix.zip。全160問を静的抽出し、証明項を直ちに与えない obtain を模範解答で使用する 60 問（136 箇所）を確認。各対象ファイルの import 後に `set_option linter.oldObtain false` を追加した。初版では lakefile.lean の leanOptions にも同じオプションを明示したが、2026-12-01 のユーザー報告で Game.Doc.Tactics のビルドが unknown configuration option となったため、第2版でパッケージ全体への指定を撤回した。対象60問のレベル単位の設定は保持する。模範解答に旧形式の obtain を使わないレベルで学習者が別解として使う場合の警告抑制は、この修正では保証しない。既存の linter.all、他のオプション、命題・模範解答・ヒント、依存バージョンは変更しない。

添付版 lean4game の GameApi/Commands/Statement.lean は Statement の scope を保存し、GameServer/Runner.lean はその scope を使用してプレイヤーの証明を実行する。レベルごとの明示設定はそのために追加した。静的検査にも設定チェックを追加した。

Lean/Lake が利用できない環境のため、Lean ビルド・実際の警告消失・正式クリア判定は未検証。

## 第3版（2026-12-01）

レベル内の設定を追加してビルドしてもプレイヤーの証明で警告が残るとの報告を受け、`lakefile.lean` の `leanOptions` に `` ⟨`weak.linter.oldObtain, false⟩ `` を追加した。Lean v4.36.0 の `Lean.Language.Lean.reparseOptions` はインポート後に `weak` 接頭辞を除去し、未登録のオプションは無視する。したがって Mathlib を読み込まないモジュールには無条件の設定を要求しない。上記のレベル単位設定も維持する。変更後はサーバーを完全に停止・再起動して検証する。公開サーバーでの確認には新しいコミットのビルドと再インポートが必要。ビルド・実機動作は未検証。

## 対象ファイル

| ファイル | 対象 obtain 数 |
|---|---:|
| `Game/Levels/ComprehensiveReview/L02_ThreeDvdOfSquare.lean` | 3 |
| `Game/Levels/ComprehensiveReview/L03_SumSqEqZero.lean` | 2 |
| `Game/Levels/ComprehensiveReview/L04_UnionEqIffSubset.lean` | 1 |
| `Game/Levels/ComprehensiveReview/L07_DivisibilityDifference.lean` | 1 |
| `Game/Levels/ComprehensiveReview/L08_DivisibilityCounterexample.lean` | 1 |
| `Game/Levels/ComprehensiveReview/L09_ProductOfDivisorsCounterexample.lean` | 4 |
| `Game/Levels/ComprehensiveReview/L10_FiveDvdSquare.lean` | 5 |
| `Game/Levels/ComprehensiveReview/L11_CoprimeSquareFive.lean` | 3 |
| `Game/Levels/ComprehensiveReview/L14_OddProductConverse.lean` | 2 |
| `Game/Levels/ComprehensiveReview/L15_CubeSubSelfDivisible.lean` | 4 |
| `Game/Levels/ComprehensiveReview/L16_LinearSystemUnique.lean` | 2 |
| `Game/Levels/ContradictionIrrationality/L02_NoLargestInteger.lean` | 1 |
| `Game/Levels/ContradictionIrrationality/L03_EvenOfEvenSquareNat.lean` | 4 |
| `Game/Levels/ContradictionIrrationality/L04_CoprimeSquareNe.lean` | 4 |
| `Game/Levels/ContradictionIrrationality/L05_SqrtTwoIrrational.lean` | 4 |
| `Game/Levels/ContradictionIrrationality/L06_NoSmallestPositive.lean` | 1 |
| `Game/Levels/ContradictionIrrationality/L07_LargerPrime.lean` | 9 |
| `Game/Levels/ContradictionIrrationality/L12_SqrtFractionSquare.lean` | 2 |
| `Game/Levels/ContradictionIrrationality/L13_ThreeDvdNat.lean` | 4 |
| `Game/Levels/ContradictionIrrationality/L14_CoprimeSquareThree.lean` | 7 |
| `Game/Levels/ContrapositionParity/L01_Contrapositive.lean` | 1 |
| `Game/Levels/ContrapositionParity/L03_NotEvenIsOdd.lean` | 1 |
| `Game/Levels/ContrapositionParity/L05_EvenOfEvenSquare.lean` | 2 |
| `Game/Levels/ContrapositionParity/L06_SquareLtFour.lean` | 1 |
| `Game/Levels/ContrapositionParity/L08_EvenNotAlwaysMultipleOfFour.lean` | 2 |
| `Game/Levels/ContrapositionParity/L10_OddOfOddSquare.lean` | 1 |
| `Game/Levels/ContrapositionParity/L11_OddFactors.lean` | 1 |
| `Game/Levels/Counterexamples/L01_PrimeTwoNotOddContradiction.lean` | 1 |
| `Game/Levels/Counterexamples/L03_FiniteChecks.lean` | 1 |
| `Game/Levels/Counterexamples/L05_PrimePolynomialCounterexample.lean` | 3 |
| `Game/Levels/Counterexamples/L06_NonnegativeSquareInjective.lean` | 2 |
| `Game/Levels/Counterexamples/L10_PositiveSquareThreeUnique.lean` | 2 |
| `Game/Levels/Counterexamples/L11_SquaresCounterexample.lean` | 2 |
| `Game/Levels/Counterexamples/L12_DivisibilityCounterexample.lean` | 2 |
| `Game/Levels/Counterexamples/L13_ContinuousNoMaximum.lean` | 3 |
| `Game/Levels/EquivalenceSets/L02_NecessaryConditionCounterexample.lean` | 2 |
| `Game/Levels/EquivalenceSets/L11_SubsetInterUnionIff.lean` | 1 |
| `Game/Levels/ExistenceUniqueness/L03_IrrationalSumOrDiff.lean` | 4 |
| `Game/Levels/ExistenceUniqueness/L04_AdditiveUnique.lean` | 1 |
| `Game/Levels/ExistenceUniqueness/L05_LinearExistsUnique.lean` | 2 |
| `Game/Levels/ExistenceUniqueness/L06_PositiveSquareUnique.lean` | 4 |
| `Game/Levels/ExistenceUniqueness/L08_TwoRealSquareRoots.lean` | 4 |
| `Game/Levels/ExistenceUniqueness/L09_UniqueRealSquareZero.lean` | 1 |
| `Game/Levels/LogicMultiples/L10_MultiplesConverse.lean` | 2 |
| `Game/Levels/ParityInequalitiesSets/L02_SquareSumInequality.lean` | 1 |
| `Game/Levels/ParityInequalitiesSets/L08_SquareLowerBound.lean` | 1 |
| `Game/Levels/ParityInequalitiesSets/L11_WeightedSquareSum.lean` | 1 |
| `Game/Levels/ProofPlanning/L04_AmGmTwo.lean` | 2 |
| `Game/Levels/ProofPlanning/L06_CancelNonzero.lean` | 2 |
| `Game/Levels/ProofPlanning/L08_ReciprocalInequality.lean` | 4 |
| `Game/Levels/ProofPlanning/L09_CancelCounterexample.lean` | 1 |
| `Game/Levels/ProofPlanning/L10_AmGmEquality.lean` | 3 |
| `Game/Levels/Quantifiers/L06_NoLargestReal.lean` | 1 |
| `Game/Levels/Quantifiers/L07_NotAllNonnegative.lean` | 1 |
| `Game/Levels/Quantifiers/L12_NegatedForallExistsTwoLayers.lean` | 2 |
| `Game/Levels/Quantifiers/L14_ExistsAndImpossible.lean` | 1 |
| `Game/Levels/ReadableProofs/L04_SquareInequalityCalc.lean` | 2 |
| `Game/Levels/ReadingMathematics/L03_AmGmCounterexample.lean` | 1 |
| `Game/Levels/ReadingMathematics/L04_AmGmNonnegative.lean` | 2 |
| `Game/Levels/ReadingMathematics/L07_SquareSumNoSign.lean` | 1 |
