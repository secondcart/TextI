# TextI ヒント表示の全体点検・修正記録

基準版：`TextI_v4.36.0_StandardHave_Q04_Q07_fix.zip`。GameServer の実装・仕様は同じ会話で提供された `lean4game-main.zip` の `doc/game/hints.md`、`server/lean/GameServer/CheckProof/FindHints.lean`、`server/lean/GameApi/Tactic/Hint.lean`、`client/src/Chat/useLevelHints.ts` を参照した。提供ソースと公開サーバーの実行バージョンが完全に一致するかは未確認。

## 結果

- 全14回・160問の Statement 内 Hint と模範タクティク列を抽出して静的点検。
- 102問の Hint を変更、58問は変更なし。
- ヒント総数 672 → 753（純増 81）。隠しヒント 265 → 355、strict 指定 3 → 210。
- 模範解答中の have は 164箇所。直前のヒントがすべて strict である箇所は 2 → 164。
- 完全同文のヒントは、枝に共通するものを統合し、別々の余りの場合分けには枝別の文面を用意した。文面の重複除去はランタイムで重複がないことの保証ではない。
- 既存の変数名・仮定名の参照を多数動的置換に変更。次の実際のモデルタクティクで参照されるローカル名を中心に機械的抽出・確認し、必要な箇所は個別調整。新たに宣言する名前や束縛変数は置換しない。すべての説明文や代替証明の命名を網羅したわけではない。
- 160問とも Statement の前半（命題・インポート・導入）、Hint を除いた模範解答のタクティク列、後半（Conclusion・解放設定など）は基準版と一致。Lean/Mathlib/GameServer のバージョン・依存関係は変更していない。

## 原因と対処

隠しヒントは、Next hint で表示するかを決めるだけである。ゴール・仮定の型が一致し、さらに追加仮定があっても、既定の非 strict ではヒントが候補に残る。隠しヒントは前ステップに対する同文除外を行わないため、have の後も同じヒントを繰り返し表示し得る。have 直前のヒントに strict を付け、以後の状態に合うヒントを補う。全ヒントを strict にすると、独自の仮定を追加する別解に不親切なので避けた。

同じコンテキスト・ゴールを持つ状態は名前や履歴では区別できない。例：P ↔ P の二つの方向、rename_i の前後、既に表示された式を show する前後。これらは必要な場合の操作を一つの共有ヒントとして説明する。厳密一致だけであらゆる重複を防ぐことはできない。Lean4Game クライアントのコードは変更していない。

## 第3回12問目の具体的な変更

`Game/Levels/Quantifiers/L12_NegatedForallExistsTwoLayers.lean` の Hint を4個から7個に変更。証明コードそのものは維持した。

```lean
intro h hall
rcases h with ⟨x, hx⟩
have he : ∃ y, R x y := by apply hall
rcases he with ⟨y, hy⟩
have hnot : ¬ R x y := by apply hx
apply hnot
exact hy
```

`have he`・`rcases he`・`have hnot` の3つのヒントに `hidden := true` と `strict := true` を設定。`intro`・`rcases h`・`apply hnot`・`exact hy` にもそのゴールに応じた独立した隠しヒントを設置。`{R}`・`{x}`・`{y}`・`{hall}`・`{hx}`・`{he}`・`{hnot}`・`{hy}` で実際のローカル名に追従する。

## 回ごとの集計

| 回 | ワールド | 問題数 | 変更問 | ヒント 前→後 | strict 後 | have |
|---|---|---:|---:|---:|---:|---:|
| 1 | Even | 6 | 5 | 22 → 23 | 0 | 0 |
| 2 | LogicMultiples | 11 | 6 | 44 → 49 | 3 | 2 |
| 3 | Quantifiers | 15 | 8 | 43 → 51 | 6 | 5 |
| 4 | ParityInequalitiesSets | 13 | 5 | 57 → 57 | 4 | 3 |
| 5 | ContrapositionParity | 12 | 7 | 77 → 77 | 11 | 9 |
| 6 | ContradictionIrrationality | 14 | 9 | 69 → 84 | 41 | 36 |
| 7 | EquivalenceSets | 11 | 9 | 79 → 77 | 4 | 3 |
| 8 | ExistenceUniqueness | 9 | 7 | 32 → 41 | 24 | 16 |
| 9 | Induction | 12 | 8 | 52 → 48 | 4 | 3 |
| 10 | Counterexamples | 14 | 10 | 43 → 50 | 21 | 17 |
| 11 | ReadableProofs | 9 | 6 | 29 → 29 | 3 | 2 |
| 12 | ProofPlanning | 11 | 5 | 44 → 53 | 26 | 22 |
| 13 | ReadingMathematics | 7 | 3 | 23 → 23 | 8 | 8 |
| 14 | ComprehensiveReview | 16 | 14 | 58 → 91 | 55 | 38 |

## 実機確認手順（未実施）

1. 差分 ZIP をプロジェクトのルートに展開する。既存ファイルはバックアップを推奨。
2. `python3 scripts/check_curriculum.py` と `python3 scripts/check_hints.py` を実行する。
3. `lake build Game.Levels.Quantifiers.L12_NegatedForallExistsTwoLayers` を実行し、まず対象問題のビルドを確認する。次に `lake build`。
4. サーバーを再起動して第3回12問目を開き、新規証明状態から各ステップで Next hint を押す。各段階で一つずつ適切なヒントを受け取れ、すでに実行した have のヒントが新規に現れないか確認。以前表示したチャット履歴は残ることがあるため、新たに追加されるメッセージと区別する。
5. 次のように模範解答とは異なる仮定名を使い、ヒント内の変数・仮定名が追従するか確認する。

```lean
intro hcounter hy
rcases hcounter with ⟨a, ha⟩
have hExists : ∃ y, R a y := by apply hy
rcases hExists with ⟨b, hb⟩
have hFalse : ¬ R a b := by apply ha
apply hFalse
exact hb
```

6. 第1回5問目（同じ二方向）、第9回の帰納法（rename_i）、第11回3問目（show）、第14回10問目（複数の余りの枝）、第14回15問目（have の連続）も確認する。
7. 独自の補助命題を余分に加える別解では、strict ヒントが出なくなることがある。クリア可能性は模範解答と別問題であり、ヒントだけの変更はタクティクの解放を変更しない。必要なら Branch に別経路の Hint を設けることを検討する。

## 検証結果と限界

- 既存の `check_curriculum.py` と追加した `check_hints.py --baseline <基準版のプロジェクトルート>` は成功した。
- 生成した ZIP は整合性検査を行った。
- Lean / lake が実行環境にないため、今回新たに追加した Hint の elaboration、実際の表示条件、プレイヤー名置換、別解、Next hint の動作は未検証。静的監査は全160問を対象としたが、全証明経路を網羅する動的監査ではない。
- 翻訳テンプレート `.i18n/en/Game.pot` は生成物として基準版のまま。ビルド時に再生成する。

## 全160問の点検一覧

| ワールド | 問 | レベルファイル | ヒント 前→後 | strict 前→後 | 主な変更 |
|---|---:|---|---:|---:|---|
| Even | 1 | `L01_EvenEighteen` | 2 → 3 | 0 → 0 | 補完 |
| Even | 2 | `L02_EvenSquare` | 4 → 5 | 0 → 0 | 補完 |
| Even | 3 | `L03_EvenMul` | 5 → 5 | 0 → 0 | 名前置換×2 |
| Even | 4 | `Prep01_Implication` | 2 → 2 | 0 → 0 | 名前置換 |
| Even | 5 | `Prep02_Iff` | 3 → 2 | 0 → 0 | 同一の二方向に共通するヒントへ統合 |
| Even | 6 | `L04_OddMinusOne` | 6 → 6 | 0 → 0 | 変更なし |
| LogicMultiples | 1 | `L01_Implication` | 1 → 2 | 0 → 0 | 補完、名前置換 |
| LogicMultiples | 2 | `L02_AndIntro` | 2 → 3 | 0 → 0 | 補完 |
| LogicMultiples | 3 | `L03_AndLeft` | 1 → 2 | 0 → 0 | 補完 |
| LogicMultiples | 4 | `L04_OrIntro` | 2 → 3 | 0 → 0 | 補完、ヒント文中の既存仮定名を個別に自動置換化 |
| LogicMultiples | 5 | `L05_OrCases` | 6 → 6 | 0 → 0 | 変更なし |
| LogicMultiples | 6 | `L06_VacuousImplication` | 2 → 2 | 0 → 0 | ヒント文中の既存仮定名を個別に自動置換化 |
| LogicMultiples | 7 | `L07_DeMorgan` | 19 → 19 | 0 → 0 | 変更なし |
| LogicMultiples | 8 | `L08_NegatedImplication` | 2 → 2 | 0 → 0 | 変更なし |
| LogicMultiples | 9 | `L09_Multiples` | 1 → 2 | 0 → 0 | 補完 |
| LogicMultiples | 10 | `L10_MultiplesConverse` | 5 → 5 | 3 → 3 | 変更なし |
| LogicMultiples | 11 | `L11_MultipleNotation` | 3 → 3 | 0 → 0 | 変更なし |
| Quantifiers | 1 | `L01_NonnegativeSquare` | 1 → 2 | 0 → 0 | 補完 |
| Quantifiers | 2 | `L02_ExistsSquareNine` | 2 → 2 | 0 → 0 | 変更なし |
| Quantifiers | 3 | `L03_PositiveSquare` | 1 → 2 | 0 → 0 | 補完 |
| Quantifiers | 4 | `L04_PositiveSquareNine` | 4 → 4 | 0 → 0 | 変更なし |
| Quantifiers | 5 | `L05_LargerReal` | 3 → 3 | 0 → 0 | 変更なし |
| Quantifiers | 6 | `L06_NoLargestReal` | 4 → 4 | 0 → 1 | 厳密化 |
| Quantifiers | 7 | `L07_NotAllNonnegative` | 2 → 3 | 0 → 1 | 補完、厳密化 |
| Quantifiers | 8 | `L08_NegatedForallExists` | 3 → 3 | 0 → 0 | 変更なし |
| Quantifiers | 9 | `L09_BetweenZeroAndX` | 4 → 5 | 0 → 0 | 補完 |
| Quantifiers | 10 | `L10_ProductZero` | 2 → 3 | 0 → 0 | 補完 |
| Quantifiers | 11 | `L11_NotAlwaysProductOne` | 4 → 4 | 0 → 0 | 変更なし |
| Quantifiers | 12 | `L12_NegatedForallExistsTwoLayers` | 4 → 7 | 0 → 3 | 7操作それぞれに個別ヒント、補助命題の段階を厳密化、R・x・y・仮定名を置換 |
| Quantifiers | 13 | `L13_ExistsImplication` | 3 → 3 | 0 → 0 | 変更なし |
| Quantifiers | 14 | `L14_ExistsAndImpossible` | 3 → 3 | 0 → 1 | 厳密化 |
| Quantifiers | 15 | `L15_UniformZeroProduct` | 3 → 3 | 0 → 0 | 変更なし |
| ParityInequalitiesSets | 1 | `L01_EvenAdd` | 6 → 6 | 0 → 0 | 変更なし |
| ParityInequalitiesSets | 2 | `L02_SquareSumInequality` | 2 → 2 | 0 → 1 | 厳密化 |
| ParityInequalitiesSets | 3 | `L03_ConsecutiveProductEven` | 10 → 10 | 0 → 1 | 厳密化、名前置換×3 |
| ParityInequalitiesSets | 4 | `Prep_InterSubsetLeft` | 3 → 3 | 0 → 0 | 名前置換×2 |
| ParityInequalitiesSets | 5 | `L04_InterAssoc` | 6 → 6 | 0 → 0 | 変更なし |
| ParityInequalitiesSets | 6 | `L05_InterUnionSubset` | 11 → 11 | 0 → 0 | 変更なし |
| ParityInequalitiesSets | 7 | `L06_PositiveDelta` | 5 → 5 | 0 → 0 | 変更なし |
| ParityInequalitiesSets | 8 | `L07_OddAdd` | 1 → 1 | 0 → 0 | 変更なし |
| ParityInequalitiesSets | 9 | `L08_SquareLowerBound` | 2 → 2 | 0 → 1 | 厳密化、名前置換 |
| ParityInequalitiesSets | 10 | `L09_ShiftedProductEven` | 3 → 3 | 0 → 0 | 変更なし |
| ParityInequalitiesSets | 11 | `L10_DifferenceMultipleOfThree` | 2 → 2 | 0 → 0 | 変更なし |
| ParityInequalitiesSets | 12 | `L11_WeightedSquareSum` | 2 → 2 | 0 → 1 | 厳密化、名前置換 |
| ParityInequalitiesSets | 13 | `L12_SquareSumCounterexample` | 4 → 4 | 0 → 0 | 変更なし |
| ContrapositionParity | 1 | `L01_Contrapositive` | 10 → 10 | 0 → 1 | 厳密化、名前置換 |
| ContrapositionParity | 2 | `L02_OddSquare` | 5 → 5 | 0 → 0 | 変更なし |
| ContrapositionParity | 3 | `L03_NotEvenIsOdd` | 6 → 6 | 0 → 2 | 厳密化×2、名前置換×2、ヒント文中の既存仮定名を個別に自動置換化 |
| ContrapositionParity | 4 | `L04_OddNotEven` | 4 → 4 | 0 → 0 | 変更なし |
| ContrapositionParity | 5 | `L05_EvenOfEvenSquare` | 5 → 5 | 0 → 2 | 厳密化×2、名前置換×2 |
| ContrapositionParity | 6 | `L06_SquareLtFour` | 9 → 9 | 0 → 2 | 厳密化×2 |
| ContrapositionParity | 7 | `L07_FourMultipleEven` | 8 → 8 | 0 → 0 | 変更なし |
| ContrapositionParity | 8 | `L08_EvenNotAlwaysMultipleOfFour` | 5 → 5 | 0 → 2 | 厳密化×2 |
| ContrapositionParity | 9 | `L09_SquareFixedPoints` | 3 → 3 | 0 → 0 | 変更なし |
| ContrapositionParity | 10 | `L10_OddOfOddSquare` | 7 → 7 | 0 → 1 | 厳密化、名前置換×3 |
| ContrapositionParity | 11 | `L11_OddFactors` | 10 → 10 | 0 → 1 | 厳密化、名前置換 |
| ContrapositionParity | 12 | `L12_InverseNotAlwaysTrue` | 5 → 5 | 0 → 0 | 変更なし |
| ContradictionIrrationality | 1 | `L01_DoubleNegation` | 3 → 3 | 0 → 0 | 変更なし |
| ContradictionIrrationality | 2 | `L02_NoLargestInteger` | 4 → 4 | 0 → 1 | 厳密化 |
| ContradictionIrrationality | 3 | `L09_NotForall` | 7 → 7 | 0 → 0 | 変更なし |
| ContradictionIrrationality | 4 | `L10_NotImplication` | 5 → 5 | 0 → 0 | 変更なし |
| ContradictionIrrationality | 5 | `L11_IsEvenIffDvd` | 1 → 1 | 0 → 0 | 変更なし |
| ContradictionIrrationality | 6 | `L03_EvenOfEvenSquareNat` | 5 → 5 | 0 → 4 | 厳密化×4 |
| ContradictionIrrationality | 7 | `L04_CoprimeSquareNe` | 11 → 11 | 0 → 4 | 厳密化×4 |
| ContradictionIrrationality | 8 | `L12_SqrtFractionSquare` | 6 → 6 | 0 → 2 | 厳密化×2 |
| ContradictionIrrationality | 9 | `L05_SqrtTwoIrrational` | 6 → 7 | 0 → 5 | 厳密化×4、名前置換、補完 |
| ContradictionIrrationality | 10 | `L06_NoSmallestPositive` | 3 → 3 | 0 → 1 | 厳密化、名前置換 |
| ContradictionIrrationality | 11 | `L07_LargerPrime` | 6 → 12 | 0 → 10 | 名前置換×5、厳密化×4、補完×6 |
| ContradictionIrrationality | 12 | `L13_ThreeDvdNat` | 6 → 8 | 0 → 6 | 厳密化×4、補完、異なる余りの各枝に最終ヒントを補完（同文でも異なる仮定型のため別のトリガー） |
| ContradictionIrrationality | 13 | `L14_CoprimeSquareThree` | 4 → 10 | 0 → 8 | 補完×6、名前置換×2、厳密化×2 |
| ContradictionIrrationality | 14 | `L08_SqrtThreeIrrational` | 2 → 2 | 0 → 0 | 変更なし |
| EquivalenceSets | 1 | `L01_SufficientCondition` | 3 → 3 | 0 → 0 | 変更なし |
| EquivalenceSets | 2 | `L02_NecessaryConditionCounterexample` | 4 → 4 | 0 → 2 | 厳密化×2、名前置換×2 |
| EquivalenceSets | 3 | `L01_IffIntro` | 3 → 2 | 0 → 0 | 変数の対応で一致し得る同値の二方向を共通ヒントに整理 |
| EquivalenceSets | 4 | `L02_EvenIffSquare` | 7 → 7 | 0 → 0 | 名前置換×2 |
| EquivalenceSets | 5 | `Prep_InterSelf` | 4 → 4 | 0 → 0 | 名前置換 |
| EquivalenceSets | 6 | `L03_InterUnionEquality` | 21 → 20 | 0 → 0 | 左右の場合に共通する同文ヒントを一本化、名前置換×2 |
| EquivalenceSets | 7 | `L04_SetSubsetAntisymm` | 3 → 2 | 0 → 0 | 二方向の包含を共通ヒントに整理 |
| EquivalenceSets | 8 | `L05_CyclicImplications` | 13 → 13 | 0 → 0 | 名前置換×6 |
| EquivalenceSets | 9 | `L10_SubsetIffInter` | 15 → 15 | 0 → 0 | 名前置換×7 |
| EquivalenceSets | 10 | `L11_SubsetInterUnionIff` | 5 → 6 | 0 → 2 | 厳密化、名前置換、補完 |
| EquivalenceSets | 11 | `L10_OddIffSquare` | 1 → 1 | 0 → 0 | 変更なし |
| ExistenceUniqueness | 1 | `L01_QuadraticRoot` | 2 → 2 | 0 → 0 | 変更なし |
| ExistenceUniqueness | 2 | `L02_ByCases` | 3 → 3 | 0 → 1 | 厳密化 |
| ExistenceUniqueness | 3 | `L03_IrrationalSumOrDiff` | 6 → 9 | 0 → 8 | 厳密化×5、名前置換×4、補完×3 |
| ExistenceUniqueness | 4 | `L04_AdditiveUnique` | 5 → 5 | 0 → 2 | 厳密化×2、名前置換×3 |
| ExistenceUniqueness | 5 | `L05_LinearExistsUnique` | 5 → 5 | 0 → 2 | 厳密化×2、名前置換×4 |
| ExistenceUniqueness | 6 | `L06_PositiveSquareUnique` | 6 → 7 | 0 → 5 | 厳密化×4、名前置換、補完、ヒント文中の既存仮定名を個別に自動置換化 |
| ExistenceUniqueness | 7 | `L07_NoRealSquareNegative` | 1 → 1 | 0 → 0 | 変更なし |
| ExistenceUniqueness | 8 | `L08_TwoRealSquareRoots` | 3 → 6 | 0 → 4 | 厳密化、補完×3 |
| ExistenceUniqueness | 9 | `L09_UniqueRealSquareZero` | 1 → 3 | 0 → 2 | 補完×2 |
| Induction | 1 | `L01_NatInduction` | 4 → 3 | 0 → 0 | 名前置換×2、rename_i 前後は同じ論理状態なので、命名が必要な場合と次の操作を一つの条件付きヒントに統合 |
| Induction | 2 | `L02_FiniteSum` | 1 → 1 | 0 → 0 | 変更なし |
| Induction | 3 | `L03_SumOdd` | 5 → 4 | 0 → 0 | 名前置換×2、rename_i 前後は同じ論理状態なので、命名が必要な場合と次の操作を一つの条件付きヒントに統合 |
| Induction | 4 | `L04_InductionStepAlone` | 2 → 2 | 0 → 0 | 変更なし |
| Induction | 5 | `L05_InductionBaseFails` | 1 → 1 | 0 → 0 | 変更なし |
| Induction | 6 | `L06_PowTwoGeSucc` | 4 → 4 | 0 → 0 | 名前置換 |
| Induction | 7 | `L07_SumFirstN` | 8 → 7 | 0 → 0 | 名前置換×2、rename_i 前後は同じ論理状態なので、命名が必要な場合と次の操作を一つの条件付きヒントに統合 |
| Induction | 8 | `L08_StrongInduction` | 5 → 4 | 0 → 0 | 名前置換×3、rename_i 前後は同じ論理状態なので、命名が必要な場合と次の操作を一つの条件付きヒントに統合 |
| Induction | 9 | `L09_PrimeDivisor` | 10 → 10 | 0 → 3 | 厳密化×3、名前置換×8 |
| Induction | 10 | `L10_ThreePowerCounterexample` | 1 → 1 | 0 → 0 | 変更なし |
| Induction | 11 | `L11_PowTwoGeSquare` | 7 → 7 | 0 → 1 | 名前置換×4、厳密化 |
| Induction | 12 | `L12_SumSquares` | 4 → 4 | 0 → 0 | 名前置換 |
| Counterexamples | 1 | `L01_PrimeTwoNotOddContradiction` | 4 → 4 | 0 → 1 | 厳密化、名前置換×2 |
| Counterexamples | 2 | `L02_PrimeTwoCounterexample` | 5 → 5 | 0 → 0 | 変更なし |
| Counterexamples | 3 | `L03_FiniteChecks` | 3 → 3 | 0 → 1 | 厳密化、名前置換×2 |
| Counterexamples | 4 | `L04_PrimePolynomialAtForty` | 1 → 1 | 0 → 0 | 変更なし |
| Counterexamples | 5 | `L05_PrimePolynomialCounterexample` | 5 → 6 | 0 → 4 | 厳密化×3、名前置換×2、補完 |
| Counterexamples | 6 | `L06_NonnegativeSquareInjective` | 4 → 5 | 0 → 3 | 厳密化×2、名前置換×2、補完、ヒント文中の既存仮定名を個別に自動置換化 |
| Counterexamples | 7 | `L07_SquareNegationEquality` | 1 → 1 | 0 → 0 | 変更なし |
| Counterexamples | 8 | `L08_EvenSquareConverse` | 1 → 1 | 0 → 0 | 変更なし |
| Counterexamples | 9 | `L09_PositiveSquareThreeAtMostOne` | 5 → 5 | 0 → 0 | 名前置換×4 |
| Counterexamples | 10 | `L10_PositiveSquareThreeUnique` | 5 → 5 | 0 → 2 | 厳密化×2、名前置換 |
| Counterexamples | 11 | `L11_SquaresCounterexample` | 2 → 3 | 0 → 2 | 厳密化、補完、名前置換 |
| Counterexamples | 12 | `L12_DivisibilityCounterexample` | 2 → 3 | 0 → 2 | 厳密化、補完、名前置換 |
| Counterexamples | 13 | `L13_ContinuousNoMaximum` | 2 → 5 | 0 → 5 | 厳密化×2、補完×3、名前置換 |
| Counterexamples | 14 | `L14_SquaredInequalityCounterexample` | 3 → 3 | 0 → 1 | 厳密化 |
| ReadableProofs | 1 | `L01_ExplicitTypes` | 6 → 6 | 0 → 0 | 名前置換×3 |
| ReadableProofs | 2 | `L02_SeparateWitnesses` | 2 → 2 | 0 → 0 | 変更なし |
| ReadableProofs | 3 | `L03_EvenAddCalc` | 6 → 5 | 0 → 0 | 名前置換×5、同じ式を明示する show の前後のヒントを統合 |
| ReadableProofs | 4 | `L04_SquareInequalityCalc` | 2 → 3 | 0 → 3 | 厳密化×2、名前置換×2、補完 |
| ReadableProofs | 5 | `L05_ProductOfMultiplesThree` | 4 → 4 | 0 → 0 | 名前置換×4 |
| ReadableProofs | 6 | `L06_DependentWitness` | 3 → 3 | 0 → 0 | 名前置換 |
| ReadableProofs | 7 | `L07_RewriteEvenSum` | 2 → 2 | 0 → 0 | 名前置換×2 |
| ReadableProofs | 8 | `L08_RepairOddSum` | 2 → 2 | 0 → 0 | 変更なし |
| ReadableProofs | 9 | `L09_ThreeMultiplesProduct` | 2 → 2 | 0 → 0 | 変更なし |
| ProofPlanning | 1 | `L01_DividesTransitive` | 4 → 4 | 0 → 0 | 変更なし |
| ProofPlanning | 2 | `L02_ReuseDivTrans` | 1 → 1 | 0 → 0 | 変更なし |
| ProofPlanning | 3 | `L03_SquareRootCondition` | 1 → 1 | 0 → 0 | 変更なし |
| ProofPlanning | 4 | `L04_SqrtMulFromUniqueness` | 4 → 4 | 0 → 0 | 変更なし |
| ProofPlanning | 5 | `L04_AmGmTwo` | 7 → 7 | 0 → 6 | 厳密化×6、名前置換 |
| ProofPlanning | 6 | `L05_MultiplesThreeSum` | 5 → 5 | 0 → 0 | 変更なし |
| ProofPlanning | 7 | `L06_CancelNonzero` | 5 → 5 | 0 → 3 | 厳密化×3、名前置換 |
| ProofPlanning | 8 | `L07_DividesAdd` | 4 → 4 | 0 → 0 | 変更なし |
| ProofPlanning | 9 | `L08_ReciprocalInequality` | 8 → 9 | 0 → 6 | 厳密化×5、名前置換×5、補完 |
| ProofPlanning | 10 | `L09_CancelCounterexample` | 2 → 3 | 0 → 2 | 厳密化、補完 |
| ProofPlanning | 11 | `L10_AmGmEquality` | 3 → 10 | 0 → 9 | 厳密化×2、補完×7、名前置換 |
| ReadingMathematics | 1 | `L01_NegativeOdd` | 3 → 3 | 0 → 0 | 変更なし |
| ReadingMathematics | 2 | `L02_NotOddFour` | 3 → 3 | 0 → 0 | 変更なし |
| ReadingMathematics | 3 | `L03_AmGmCounterexample` | 3 → 3 | 0 → 1 | 厳密化 |
| ReadingMathematics | 4 | `L04_AmGmNonnegative` | 7 → 7 | 0 → 6 | 厳密化×6、名前置換×2 |
| ReadingMathematics | 5 | `L05_OddSquareReadable` | 2 → 2 | 0 → 0 | 変更なし |
| ReadingMathematics | 6 | `L06_OddExamples` | 3 → 3 | 0 → 0 | 変更なし |
| ReadingMathematics | 7 | `L07_SquareSumNoSign` | 2 → 2 | 0 → 1 | 厳密化、名前置換 |
| ComprehensiveReview | 1 | `L01_SquareAddSelfEven` | 5 → 5 | 0 → 1 | 厳密化 |
| ComprehensiveReview | 2 | `L02_ThreeDvdOfSquare` | 5 → 7 | 0 → 5 | 厳密化×3、名前置換×2、補完、異なる余りの各枝に最終ヒントを補完（同文でも異なる仮定型のため別のトリガー） |
| ComprehensiveReview | 3 | `L03_SumSqEqZero` | 5 → 5 | 0 → 2 | 厳密化×2、名前置換×2 |
| ComprehensiveReview | 4 | `L04_UnionEqIffSubset` | 6 → 6 | 0 → 1 | 厳密化、名前置換 |
| ComprehensiveReview | 5 | `L05_SixDvdSevenPow` | 6 → 5 | 0 → 0 | rename_i 前後は同じ論理状態なので、命名が必要な場合と次の操作を一つの条件付きヒントに統合 |
| ComprehensiveReview | 6 | `L06_SumNaturalsBound` | 5 → 5 | 0 → 0 | 名前置換×2 |
| ComprehensiveReview | 7 | `L07_DivisibilityDifference` | 1 → 3 | 0 → 2 | 補完×2 |
| ComprehensiveReview | 8 | `L08_DivisibilityCounterexample` | 1 → 4 | 0 → 3 | 補完×3 |
| ComprehensiveReview | 9 | `L09_ProductOfDivisorsCounterexample` | 1 → 7 | 0 → 6 | 補完×6 |
| ComprehensiveReview | 10 | `L10_FiveDvdSquare` | 3 → 11 | 0 → 10 | 厳密化×2、名前置換×2、補完×5、異なる余りの各枝に最終ヒントを補完（同文でも異なる仮定型のため別のトリガー） |
| ComprehensiveReview | 11 | `L11_CoprimeSquareFive` | 3 → 11 | 0 → 10 | 補完×8、厳密化×2、名前置換 |
| ComprehensiveReview | 12 | `L12_SqrtFiveIrrational` | 1 → 1 | 0 → 0 | 変更なし |
| ComprehensiveReview | 13 | `L13_OddProduct` | 2 → 2 | 0 → 0 | 変更なし |
| ComprehensiveReview | 14 | `L14_OddProductConverse` | 3 → 5 | 0 → 4 | 厳密化×2、名前置換、補完×2 |
| ComprehensiveReview | 15 | `L15_CubeSubSelfDivisible` | 9 → 9 | 0 → 8 | 厳密化×8 |
| ComprehensiveReview | 16 | `L16_LinearSystemUnique` | 2 → 5 | 0 → 3 | 名前置換、補完×3 |
