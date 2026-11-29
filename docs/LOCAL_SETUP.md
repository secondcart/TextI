# ローカル起動・教材開発ガイド

この文書は開発者向けです。Lean Game Serverでプレイする学習者が以下の環境構築を行う必要はありません。

以下は従来のローカル用パッチを使用する手順です。公式サーバーへの公開手順ではありません。公開互換性の確認では、パッチを適用していない環境を別途用意してください。

コマンド例ではゲームのフォルダー名を `TextI` としています。既存のフォルダー名が `even_game` などの場合は、ご自身の環境に合わせて読み替えてください。

## Windows 11からローカルで遊ぶ

WSL2（Ubuntu）のターミナルで作業します。WSL2 が未導入の場合は、管理者権限の PowerShell で `wsl --install -d Ubuntu` を実行し、Ubuntu の初期設定を済ませてください。 [WSL のインストール手順](https://learn.microsoft.com/ja-jp/windows/wsl/install)

Ubuntu では `sudo apt update` と `sudo apt install -y git curl` を実行し、`elan` と `nvm` を導入します。ターミナルを開き直して `nvm install 22.23.2` を実行すると、確認済みの Node.js と npm を使えます。 [elan の導入手順](https://github.com/leanprover/elan#installation) · [nvm の導入手順](https://github.com/nvm-sh/nvm#installing-and-updating)

1. `TextI` フォルダーを開いて依存関係を取得します。GameServer に Raw code 用のパッチを適用してからビルドします。`lean-toolchain` で指定した Lean 4.35.0 は、初回実行時に elan が取得します。

   ```bash
   cd TextI
   lake exe cache get Mathlib.Tactic.NormNum Mathlib.Tactic.Ring Mathlib.Basic.Real.Basic \
     Mathlib.Tactic.Linarith Mathlib.Tactic.Positivity Mathlib.Tactic.Push \
     Mathlib.Algebra.Ring.Int.Parity Mathlib.Data.Set.Defs Mathlib.Tactic.Contrapose \
     Mathlib.Data.Nat.Prime.Basic Mathlib.Data.Nat.Prime.Infinite Mathlib.Tactic.ApplyAt \
     Mathlib.NumberTheory.Real.Irrational Mathlib.Basic.ExistsUnique \
     Mathlib.Data.Set.Basic Mathlib.Tactic.FieldSimp Mathlib.Tactic.NormNum.BigOperators \
     Mathlib.Topology.Continuous Mathlib.Topology.MetricSpace.Pseudo.Defs
   git -C .lake/packages/GameServer apply "$PWD/patches/gameserver-raw-bullet-goals.patch"
   git -C .lake/packages/GameServer apply "$PWD/patches/gameserver-raw-nested-goals.patch"
   lake build
   lake build GameServer
   ```

   ゲーム用の Mathlib キャッシュは、この手順で依存モジュールに絞って取得します。Lean は起動時にキャッシュ内の参照索引も読み込むため、Mathlib 全体のビルドキャッシュを入れると、証明判定がメモリ不足でタイムアウトすることがあります。

2. 同じ親フォルダーに Lean4Game の `v4.35.0` を用意し、起動します。初回はリポジトリを取得し、Raw code のゴール表示と記号入力、Theorems の定理名表示に対応するパッチを適用してから画面をビルドします。メモリ使用量を抑えるため、ビルド済みの画面を Vite のプレビューで配信します。

   ```bash
   cd ..
   git clone --branch v4.35.0 --depth 1 https://github.com/leanprover-community/lean4game.git leangame
   cd leangame
   git apply ../TextI/patches/lean4game-raw-goals.patch
   git apply ../TextI/patches/lean4game-raw-unicode.patch
   git apply ../TextI/patches/lean4game-raw-caret.patch
   git apply ../TextI/patches/lean4game-raw-bullet-goals.patch
   git apply ../TextI/patches/lean4game-raw-nested-goals.patch
   git apply ../TextI/patches/lean4game-theorem-names.patch
   CYPRESS_INSTALL_BINARY=0 npm ci
   npm run build:client
   HOST=127.0.0.1 LEAN_NUM_THREADS=2 npm exec -- concurrently --kill-others \
     "npm run start:server" \
     "npm --workspace client run preview -- --host 127.0.0.1 --port 3000 --strictPort"
   ```

3. Windows のブラウザで [ゲームを開く](http://localhost:3000/g/local/TextI)。または [第1回「偶数」を直接開く](http://localhost:3000/g/local/TextI/even/1)。フォルダー名を変えた場合は URL の `TextI` も変更してください。終了するときはサーバーを起動したターミナルで `Ctrl+C` を押します。

既存のローカル環境を更新する場合は、未適用のパッチを上の手順で追加します。`leangame` 側にパッチを追加した場合は `npm run build:client` を実行します。GameServer 側にパッチを追加した場合は `TextI` で `lake build` と `lake build GameServer` を実行します。ビルド後にブラウザを再読み込みします。

Chat の説明を読みながら、`Typewriter` の証明欄に `by` の後に続くタクティクを書き、`Enter` または `Execute` で実行します。初回は Lean の起動後に入力欄が有効になります。ゴールがすべて解消され、Lean のエラーと警告がなくなるとクリアです。入力したステップをやり直すには `Retry` を使います。ゲームの教材とクリアメッセージは日本語です。Lean4Game の共通ボタンや Lean の診断には英語が表示されます。

`have … := by` や `calc` のように一手が複数行になるときは、Typewriter で Ctrl+Enter を押して改行し、内側の証明を字下げして書きます。書き終わったら Enter でまとめて実行します。

`Theorems` の一覧には、`pow_two` のように証明で使う Lean の名前が表示されます。名前をクリックすると、日本語の説明と定理の型を確認できます。

`Raw code` では複数行の証明をまとめて編集できます。カーソルを動かすと、その位置のゴールと仮定が `Active Goal` に表示されます。`have … := by` の内側では補題のゴールを確認できます。字下げした空行でも内側の状態が表示され、字下げを戻すと外側の証明に切り替わります。`·` で分けた場合も、各場合のゴールと仮定を確認できます。Lean の診断はゴールの下に表示されます。

Raw code でも Typewriter と同じ記号入力を使えます。たとえば `\<>` と打つと `⟨⟩` が入り、カーソルが括弧の間に移動します。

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
- Lean、Mathlib、Lean4Game は `v4.35.0` に合わせています。`lake-manifest.json` が Mathlib と GameServer の取得コミットを固定します。[ローカル起動](https://github.com/leanprover-community/lean4game/blob/v4.35.0/doc/game/running_locally.md) · [ゲームの作成](https://github.com/leanprover-community/lean4game/blob/v4.35.0/doc/game/create_game.md)


## 既存の学習進捗について

登録されているレベルファイルの合計は **160** です（`Game/Levels/` 内の各ワールド集約ファイルの `import` に基づく）。この数字はビルド成功・全問クリアを検証した件数ではありません。今回の改訂では前提練習を4問挿入したため、第1・4・7回の一部レベル番号が変更されました。既存のブラウザ進捗と保存コードをバックアップし、`docs/REVIEW_CHANGES.md` の番号対応表を確認してください。
