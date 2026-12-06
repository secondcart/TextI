# 第12回の再構成

第11回縮小版（全154問）を基に、第12回を11問から8問に縮小・並べ替えた。全14回・151問。ワールドID `ProofPlanning` と残すファイル名、命題、模範解答は維持した。

## 問題番号対応表

| 旧番号 | 新番号 | ファイル・対応 |
| --- | --- | --- |
| 1 | 1 | `L01_DividesTransitive.lean` |
| 2 | 1のConclusion | `L02_ReuseDivTrans.lean` を削除し、`dvd_trans` の別解を統合 |
| 3 | 2 | `L03_SquareRootCondition.lean` |
| 4 | 3 | `L04_SqrtMulFromUniqueness.lean` |
| 5 | 4 | `L04_AmGmTwo.lean` |
| 6 | 削除 | `L05_MultiplesThreeSum.lean` |
| 7 | 6 | `L06_CancelNonzero.lean` |
| 8 | 削除 | `L07_DividesAdd.lean` |
| 9 | 8 | `L08_ReciprocalInequality.lean` |
| 10 | 7 | `L09_CancelCounterexample.lean` |
| 11 | 5 | `L10_AmGmEquality.lean` |

`dvd_trans` の解放を新第1問へ移し、クリア後に別解として説明する。ゲームでは定義から証明する模範解答を維持するが、定理を使う別解を禁止しない。`sub_eq_zero` の解放を新第5問へ移す。`False.elim` は新第6問、`div_nonneg` は新第8問。平方根の積の定理 `sqrt_mul_of_nonneg_custom` は新第3問に残す（第13回第4問でも使用）。

基本的な証明手順は回の導入で短く振り返るだけにし、ゴールとタクティクの対応表と相加平均・相乗平均の問題にあった Typewriter の `have` の定型説明は削除した。後続問題への参照番号、補助命題の数学的な理由、旧第3問の別解の `have ... := by ...` を整理した。

## 既存プロジェクトへ反映する場合

Gitパッチか、変更・追加ファイルのみのZIPと以下の3ファイルの削除を利用する。単純な上書きだけでは削除が反映されない。

- `Game/Levels/ProofPlanning/L02_ReuseDivTrans.lean`
- `Game/Levels/ProofPlanning/L05_MultiplesThreeSum.lean`
- `Game/Levels/ProofPlanning/L07_DividesAdd.lean`

ブラウザの学習進捗と保存コードをバックアップしてから反映する。ファイル名の番号と新しいレベル番号は一致しない場合がある。

## 静的確認結果

`check_curriculum.py`、`check_hints.py`、`check_inventory_docs.py` は成功。登録は全14回・151問、ヒントは737個から727個、同一問題内の完全同文のヒントは0件。残った161個の `have` 直前の厳密なヒントを維持。残した151問の命題・模範解答は旧版と一致し、第12回以外の143問のファイルはバイト単位で一致する。ローカルの `Game` モジュールのインポート先はすべて存在する。Leanの型検査・ゲーム上の解放や表示・クリア判定は未実施。過去の監査報告とその検査ログは当時の記録として保持する。
