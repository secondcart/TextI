# 標準的な have への移行（Lean v4.36.0）

## 基準と目的

前回の `TextI_v4.36.0_FlatProof_oldObtain_fix2.zip` に `TextI_oldObtain_weak_fix_changed_files.zip` を適用した状態を基準とした。Mathlib の旧形式 obtain のリンター警告がゲームのクリア判定を妨げること、通常の VS Code での名前解決問題が報告されたことから、教育目的であっても非推奨構文に依存しない方針へ変更する。

- 全160問を静的抽出。60問の旧形式 obtain 136箇所を、証明を与える標準構文へ移行。
- 複数ゴールは原則として先頭から証明。短い補助命題は `have h : P := by ...` の1行にまとめる。セミコロンは by 内のタクティクの区切り。内部ゴールの個別表示を前提としない。
- 長い補助証明は、可能な範囲で複数の数学的事実に分ける。特に第14回15問では、3で割った余りごとに補助命題を用意する。
- 第2回10問では、整除記号を次問で学ぶ順序を維持するため MultipleOf を維持。`h 5`、`h 5 h5`、`exact ((h 5) h5)` の意味を Introduction で説明する。ヒントでは既存の仮定名の置換を保持する。
- 正常な `obtain ⟨k, rfl⟩ := hp` は残す。リンターの回避設定（各レベルの set_option、lakefile の weak オプション）を撤回する。既存の linter.all 設定・依存関係は変更しない。
- Statement の宣言部分、World/Level/Title、解放設定、依存固定ファイルが変更されていないことを静的に比較した。
- 旧方式を説明する教材文・コード例・タクティク辞書・現行運用ドキュメント・静的検査を更新。以前の変更記録は履歴として保持。自動生成の翻訳テンプレートは再生成していない。

## ローカルでの検証

この成果物は静的検査済みだが、Lean の実行環境がなく、ビルド、Hint の elaboration、使用制限、ゲーム内のクリアは未検証。

まず次のコマンドを実行する。Mathlib のローカルパッチは不要。依存の更新も不要。

```bash
cd ~/develop/lean/TextI
python3 scripts/check_curriculum.py
lake build Game.Levels.LogicMultiples.L10_MultiplesConverse
lake build Game.Levels.ComprehensiveReview.L15_CubeSubSelfDivisible
set -o pipefail
lake build 2>&1 | tee build.log
```

第2回10問の入力例:

```lean
intro h
have h5 : MultipleOf 5 5 := by unfold MultipleOf; use 1; norm_num
have h10 : MultipleOf 10 5 := by exact h 5 h5
rcases h10 with ⟨k, hk⟩
omega
```

ゲームサーバーを停止・再起動して、Typewriter で各 have を1行入力し、仮定が増え、警告なしに Level completed! になることを確認する。別の仮定名を使用した場合もヒントを確認する。今回の変更で oldObtain の警告を生成する構文は除いたが、他の警告をすべて除去する作業ではない。

コンパイルエラーがあるときは `grep -n '^error:' build.log` を確認する。公開用の push / 再 Import はビルド・実機確認の後に行う。
