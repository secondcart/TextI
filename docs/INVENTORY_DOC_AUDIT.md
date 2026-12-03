# Inventory 定理・定義辞書点検

基準: TextI_v4.36.0_HintAudit_Q12_Q13_Q15_W04L04_fix.zip

## 対象と変更内容

- TheoremDoc 97登録（95種類）・DefinitionDoc 17登録（17種類）、計114登録を変更。
- 表示名に正確なLean識別子を追記。詳細欄に数学的意味、使用条件、コード断片、得られるゴールや事実を追記。
- `exists_rat_of_not_irrational` と `Real.sqrt_nonneg` の重複登録ではタイトル・説明を統一。登録自体は変更しない。
- 定義や数を表す項は、単独のタクティクでないものを区別した。
- 全160問の命題・証明本体・Hint・解放指定・インポート・依存関係・レベル番号を維持した。元ZIPと比較し、Leanファイルの変更が定理・定義辞書のコメント・表示タイトルだけであることを検査した。
- 既存の生成済み翻訳テンプレートは変更していない（ビルド時の再生成に委ねる）。ゲーム本体のUIは変更しない。

## 静的検査

### カリキュラム

```text
OK even: 6 levels
OK LogicMultiples: 11 levels
OK Quantifiers: 15 levels
OK ParityInequalitiesSets: 13 levels
OK ContrapositionParity: 12 levels
OK ContradictionIrrationality: 14 levels
OK EquivalenceSets: 11 levels
OK ExistenceUniqueness: 9 levels
OK Induction: 12 levels
OK Counterexamples: 14 levels
OK ReadableProofs: 9 levels
OK ProofPlanning: 11 levels
OK ReadingMathematics: 7 levels
OK ComprehensiveReview: 16 levels
OK 160 registered levels; Statement/Introduction/Conclusion; no explicit sorry/admit in extracted model proofs
OK model proofs: flat top-level steps; inline have proofs allowed; no obsolete obtain
OK no oldObtain linter workaround in package or levels
NOT checked: Lean elaboration, theorem whitelist, runtime difficulty restrictions, clear status, UI
```

### ヒント

```text
OK even: 6 levels; 23 hints; 0/0 have steps with strict hints
OK LogicMultiples: 11 levels; 49 hints; 2/2 have steps with strict hints
OK Quantifiers: 15 levels; 52 hints; 5/5 have steps with strict hints
OK ParityInequalitiesSets: 13 levels; 57 hints; 3/3 have steps with strict hints
OK ContrapositionParity: 12 levels; 77 hints; 9/9 have steps with strict hints
OK ContradictionIrrationality: 14 levels; 84 hints; 36/36 have steps with strict hints
OK EquivalenceSets: 11 levels; 77 hints; 3/3 have steps with strict hints
OK ExistenceUniqueness: 9 levels; 41 hints; 16/16 have steps with strict hints
OK Induction: 12 levels; 48 hints; 3/3 have steps with strict hints
OK Counterexamples: 14 levels; 50 hints; 17/17 have steps with strict hints
OK ReadableProofs: 9 levels; 29 hints; 2/2 have steps with strict hints
OK ProofPlanning: 11 levels; 53 hints; 22/22 have steps with strict hints
OK ReadingMathematics: 7 levels; 23 hints; 8/8 have steps with strict hints
OK ComprehensiveReview: 16 levels; 91 hints; 38/38 have steps with strict hints
TOTAL: {'hints': 754, 'hidden': 356, 'strict': 210, 'repeated_text_entries': 0, 'have': 164, 'have_strict': 164}
NOT checked: Lean elaboration, goal/context matching, alternate proofs, variable-name rendering, Next hint UI
```

### Inventory

```text
OK TheoremDoc: 97 registrations, 95 unique identifiers
OK DefinitionDoc: 17 registrations, 17 unique identifiers
OK identifiers, headings, code fragments, duplicate titles, and explicit NewTheorem/NewDefinition coverage
NOT checked: Lean elaboration of Markdown examples, runtime availability, UI rendering
```

## 未検証事項

Lean/Lakeがこの実行環境に存在しないため、ビルド・各Markdown使用例の型検査・実機表示・タクティク解放下での動作は未検証。コード例は対応する文脈で使う断片であり、独立した完全なLeanプログラムではない。

ローカル環境で以下を実施し、Inventoryの表示と使用例を確認する。

```bash
python3 scripts/check_curriculum.py
python3 scripts/check_hints.py
python3 scripts/check_inventory_docs.py
lake build
```

## 変更したLeanファイル（64）

- `Game/Doc/ContradictionIrrationality.lean`
- `Game/Doc/ContrapositionParity.lean`
- `Game/Doc/Counterexamples.lean`
- `Game/Doc/EquivalenceSets.lean`
- `Game/Doc/Induction.lean`
- `Game/Doc/ParityInequalitiesSets.lean`
- `Game/Doc/ProofPlanning.lean`
- `Game/Doc/Quantifiers.lean`
- `Game/Levels/ComprehensiveReview/L01_SquareAddSelfEven.lean`
- `Game/Levels/ComprehensiveReview/L02_ThreeDvdOfSquare.lean`
- `Game/Levels/ComprehensiveReview/L03_SumSqEqZero.lean`
- `Game/Levels/ComprehensiveReview/L04_UnionEqIffSubset.lean`
- `Game/Levels/ComprehensiveReview/L05_SixDvdSevenPow.lean`
- `Game/Levels/ComprehensiveReview/L06_SumNaturalsBound.lean`
- `Game/Levels/ComprehensiveReview/L10_FiveDvdSquare.lean`
- `Game/Levels/ComprehensiveReview/L11_CoprimeSquareFive.lean`
- `Game/Levels/ComprehensiveReview/L15_CubeSubSelfDivisible.lean`
- `Game/Levels/ContradictionIrrationality/L02_NoLargestInteger.lean`
- `Game/Levels/ContradictionIrrationality/L03_EvenOfEvenSquareNat.lean`
- `Game/Levels/ContradictionIrrationality/L04_CoprimeSquareNe.lean`
- `Game/Levels/ContradictionIrrationality/L05_SqrtTwoIrrational.lean`
- `Game/Levels/ContradictionIrrationality/L07_LargerPrime.lean`
- `Game/Levels/ContradictionIrrationality/L08_SqrtThreeIrrational.lean`
- `Game/Levels/ContradictionIrrationality/L11_IsEvenIffDvd.lean`
- `Game/Levels/ContradictionIrrationality/L12_SqrtFractionSquare.lean`
- `Game/Levels/ContradictionIrrationality/L13_ThreeDvdNat.lean`
- `Game/Levels/ContradictionIrrationality/L14_CoprimeSquareThree.lean`
- `Game/Levels/ContrapositionParity/L02_OddSquare.lean`
- `Game/Levels/ContrapositionParity/L03_NotEvenIsOdd.lean`
- `Game/Levels/ContrapositionParity/L04_OddNotEven.lean`
- `Game/Levels/ContrapositionParity/L05_EvenOfEvenSquare.lean`
- `Game/Levels/ContrapositionParity/L06_SquareLtFour.lean`
- `Game/Levels/ContrapositionParity/L07_FourMultipleEven.lean`
- `Game/Levels/ContrapositionParity/L10_OddOfOddSquare.lean`
- `Game/Levels/ContrapositionParity/L11_OddFactors.lean`
- `Game/Levels/Counterexamples/L05_PrimePolynomialCounterexample.lean`
- `Game/Levels/Counterexamples/L06_NonnegativeSquareInjective.lean`
- `Game/Levels/Counterexamples/L09_PositiveSquareThreeAtMostOne.lean`
- `Game/Levels/EquivalenceSets/L02_EvenIffSquare.lean`
- `Game/Levels/EquivalenceSets/L03_InterUnionEquality.lean`
- `Game/Levels/EquivalenceSets/L04_SetSubsetAntisymm.lean`
- `Game/Levels/Even/L02_EvenSquare.lean`
- `Game/Levels/Even/L03_EvenMul.lean`
- `Game/Levels/ExistenceUniqueness/L05_LinearExistsUnique.lean`
- `Game/Levels/ExistenceUniqueness/L06_PositiveSquareUnique.lean`
- `Game/Levels/Induction/L06_PowTwoGeSucc.lean`
- `Game/Levels/Induction/L07_SumFirstN.lean`
- `Game/Levels/Induction/L09_PrimeDivisor.lean`
- `Game/Levels/Induction/L11_PowTwoGeSquare.lean`
- `Game/Levels/LogicMultiples/L11_MultipleNotation.lean`
- `Game/Levels/ParityInequalitiesSets/L01_EvenAdd.lean`
- `Game/Levels/ParityInequalitiesSets/L02_SquareSumInequality.lean`
- `Game/Levels/ParityInequalitiesSets/L03_ConsecutiveProductEven.lean`
- `Game/Levels/ProofPlanning/L01_DividesTransitive.lean`
- `Game/Levels/ProofPlanning/L04_AmGmTwo.lean`
- `Game/Levels/ProofPlanning/L04_SqrtMulFromUniqueness.lean`
- `Game/Levels/ProofPlanning/L08_ReciprocalInequality.lean`
- `Game/Levels/ReadableProofs/L03_EvenAddCalc.lean`
- `Game/Levels/ReadableProofs/L05_ProductOfMultiplesThree.lean`
- `Game/Levels/ReadingMathematics/L03_AmGmCounterexample.lean`
- `Game/Levels/ReadingMathematics/L05_OddSquareReadable.lean`
- `Game/Topics/Even.lean`
- `Game/Topics/Multiples.lean`
- `Game/Topics/Parity.lean`
