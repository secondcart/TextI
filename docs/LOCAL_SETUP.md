# ローカル起動・教材開発ガイド

この文書は開発者向けです。Lean Game Serverでプレイする学習者が以下の環境構築を行う必要はありません。

以下は v4.36.0 の未改変の公式環境を用いる手順です。旧ローカル用パッチは履歴として patches/ に残していますが、Flat Proof の学習には不要です。公式 Issue の再現確認には適用しないでください。

コマンド例ではゲームのフォルダー名を `TextI` としています。既存のフォルダー名が `even_game` などの場合は、ご自身の環境に合わせて読み替えてください。

## Windows 11からローカルで遊ぶ

WSL2（Ubuntu）のターミナルで作業します。WSL2 が未導入の場合は、管理者権限の PowerShell で `wsl --install -d Ubuntu` を実行し、Ubuntu の初期設定を済ませてください。 [WSL のインストール手順](https://learn.microsoft.com/ja-jp/windows/wsl/install)

Ubuntu では `sudo apt update` と `sudo apt install -y git curl` を実行し、`elan` と `nvm` を導入します。ターミナルを開き直して `nvm install 22.23.2` を実行すると、確認済みの Node.js と npm を使えます。 [elan の導入手順](https://github.com/leanprover/elan#installation) · [nvm の導入手順](https://github.com/nvm-sh/nvm#installing-and-updating)

1. `TextI` フォルダーを開いて依存関係を取得します。公式 GameServer のままビルドします。`lean-toolchain` で指定した Lean 4.36.0 は、初回実行時に elan が取得します。

   ```bash
   cd TextI
   lake exe cache get Mathlib.Tactic.NormNum Mathlib.Tactic.Ring Mathlib.Basic.Real.Basic \
     Mathlib.Tactic.Linarith Mathlib.Tactic.Positivity Mathlib.Tactic.Push \
     Mathlib.Algebra.Ring.Int.Parity Mathlib.Data.Set.Defs Mathlib.Tactic.Contrapose \
     Mathlib.Data.Nat.Prime.Basic Mathlib.Data.Nat.Prime.Infinite Mathlib.Tactic.ApplyAt \
     Mathlib.NumberTheory.Real.Irrational Mathlib.Basic.ExistsUnique \
     Mathlib.Data.Set.Basic Mathlib.Tactic.FieldSimp Mathlib.Tactic.NormNum.BigOperators \
     Mathlib.Topology.Continuous Mathlib.Topology.MetricSpace.Pseudo.Defs
   lake build
   lake build GameServer
   ```

   ゲーム用の Mathlib キャッシュは、この手順で依存モジュールに絞って取得します。Lean は起動時にキャッシュ内の参照索引も読み込むため、Mathlib 全体のビルドキャッシュを入れると、証明判定がメモリ不足でタイムアウトすることがあります。

2. 同じ親フォルダーに Lean4Game の `v4.36.0` を用意し、起動します。初回はリポジトリを取得し、独自パッチは適用せずに画面をビルドします。メモリ使用量を抑えるため、ビルド済みの画面を Vite のプレビューで配信します。

   ```bash
   cd ..
   git clone --branch v4.36.0 --depth 1 https://github.com/leanprover-community/lean4game.git leangame
   cd leangame
   CYPRESS_INSTALL_BINARY=0 npm ci
   npm run build:client
   HOST=127.0.0.1 LEAN_NUM_THREADS=2 npm exec -- concurrently --kill-others \
     "npm run start:server" \
     "npm --workspace client run preview -- --host 127.0.0.1 --port 3000 --strictPort"
   ```

3. Windows のブラウザで [ゲームを開く](http://localhost:3000/g/local/TextI)。または [第1回「偶数」を直接開く](http://localhost:3000/g/local/TextI/even/1)。フォルダー名を変えた場合は URL の `TextI` も変更してください。終了するときはサーバーを起動したターミナルで `Ctrl+C` を押します。

既存環境では依存関係を確認し、教材を更新したら TextI で `lake build` と `lake build GameServer` を実行します。起動中のサーバーを再起動し、ブラウザを再読み込みします。

Chat の説明を読みながら、`Typewriter` の証明欄に `by` の後に続くタクティクを書き、`Enter` または `Execute` で実行します。初回は Lean の起動後に入力欄が有効になります。ゴールがすべて解消され、Lean のエラーと警告がなくなるとクリアです。入力したステップをやり直すには `Retry` を使います。ゲームの教材とクリアメッセージは日本語です。Lean4Game の共通ボタンや Lean の診断には英語が表示されます。

Typewriter ではタクティクを1行ずつ実行します。短い補助命題は `have h : P := by ...` と1行で入力します。複数ゴールは先頭から順に閉じます。

`Theorems` の一覧から使用可能な定理と説明を確認できます。表示名や操作は公式クライアントに従います。

`Raw code` はデバッグ用の画面です。入れ子の `·`、`have ... := by`、`calc` などでは個々のタクティクのゴール情報が取得できない場合があります。通常の学習には Typewriter を使用してください。


## 問題を追加する

1. `Game/Levels/Even/L07_問題名.lean` を作り、`import Game.Topics.Even` に続けて `World "even"`、`Level 7`、`Title` を指定します。同じワールドのレベル番号は `1` から連番にします。
2. `Introduction` に説明を書きます。証明の途中で Chat に案内を出す場合は、`Statement` の証明内で `Hint` を使います。複数のレベルで共有する定義や補題は専用モジュールに置いて、必要なレベルから `import` します。偶数の定義は `Game/Topics/Even.lean` にあります。
3. `Statement 問題名 … := by` に命題と教材作成者用の完全な証明を書き、`Conclusion` にクリア時の文章を書きます。`Statement` の証明はプレイヤーの初期入力欄には表示されません。必要なタクティクは `Game/Doc/Tactics.lean` の `TacticDoc` で説明し、最初に使うレベルで `NewTactic` で解放します。
4. ワールドの集約ファイル `Game/Levels/Even.lean` に新しいレベルの `import` を追加し、`lake build` を実行します。開いたままのゲームはページを再読み込みします。

新しいワールドを追加する場合は `Game/Levels/<ワールドID>/` にレベルを作り、`Game/Levels/<ワールドID>.lean` から順に読み込みます。集約ファイルに `World`、`Title`、`Introduction` を指定し、`Game.lean` の `MakeGame` より前で集約ファイルを読み込んでください。

## 改訂版の確認

`python3 scripts/check_curriculum.py` で教材の登録・レベル番号などを静的に確認できます。実際のクリア判定、タクティク制限、模範解答の確認手順は `docs/QA_CHECKLIST.md` を参照してください。

## バージョンと公式資料

- テンプレートは GameSkeleton のコミット `82ac89ab727e5149d19ac1c3e899d7d3e9378fef` を使用しています。[GameSkeleton のソース](https://github.com/hhu-adam/GameSkeleton/tree/82ac89ab727e5149d19ac1c3e899d7d3e9378fef)
- Lean、Mathlib、Lean4Game は `v4.36.0` に合わせています。`lake-manifest.json` が Mathlib と GameServer の取得コミットを固定します。[ローカル起動](https://github.com/leanprover-community/lean4game/blob/v4.36.0/doc/game/running_locally.md) · [ゲームの作成](https://github.com/leanprover-community/lean4game/blob/v4.36.0/doc/game/create_game.md)


## 既存の学習進捗について

第8回の末尾に順序対の練習を1問追加しました。登録されているレベルファイルの合計は **147** です（`Game/Levels/` 内の各ワールド集約ファイルの `import` に基づく）。この数字はビルド成功・全問クリアを検証した件数ではありません。過去の改訂では第1・4・7回の一部レベル番号が変更されました（`docs/REVIEW_CHANGES.md`）。第11回を9問から3問に縮小した改訂に続き、第12回を11問から8問に縮小・並べ替えました。続いて第13回を7問から2問に縮小しました。既存のブラウザ進捗と保存コードをバックアップし、`docs/READABLE_PROOFS_REDUCTION.md`、`docs/PROOF_PLANNING_REDUCTION.md`、`docs/READING_MATHEMATICS_REDUCTION.md` の番号対応表を確認してください。

第14回の総合演習は16問を維持したまま7問の命題を差し替えました。旧第1・2・4・10・11・12・14問の保存済み証明は新しい命題に対応しません。更新前に進捗をバックアップし、必要に応じて該当問題を最初から解き直してください。詳細は `docs/COMPREHENSIVE_REVIEW_REVISION.md` を参照してください。
