# Lean 4で学ぶ数学の証明

第1回「偶数」では、18が偶数であること、偶数の2乗が偶数であること、偶数と任意の整数の積が偶数であることを、3つのレベルに分けて証明します。最初の2問は Chat の説明に沿ってタクティクを試し、3問目は学んだことを使って自分で解きます。

第2回「命題論理と倍数の証明」では、含意、連言、選言、否定を使う6問と、10の倍数が5の倍数であることを示す1問に取り組みます。標準のルールでは、第1回をクリアすると第2回に進めます。

第3回「全称命題・存在命題と不等式」では、実数を題材に `∀`、`∃`、不等式や反例の扱いを学びます。1〜8問目は Chat の案内付き、9〜11問目は必要に応じてヒントを開ける演習です。標準のルールでは、第2回をクリアすると第3回に進めます。

第4回「偶奇・不等式・集合の証明」では、偶奇による場合分け、2乗を使った不等式、集合の包含関係を学びます。1〜6問目は Chat の案内付き、7〜9問目は必要に応じてヒントを開ける演習です。標準のルールでは、第3回をクリアすると第4回に進めます。

第5回「対偶法・背理法と偶奇の証明」では、対偶や背理法で証明を組み立て、すでに証明した偶奇の定理を使います。1〜8問目は Chat の案内付き、9〜11問目は必要に応じてヒントを開ける演習です。標準のルールでは、第4回をクリアすると第5回に進めます。

第6回「対偶法・背理法と偶奇の証明」では、二重否定、自然数の割り切りと互いに素、平方根の無理数性を学びます。1〜5問目は Chat の案内付き、6〜8問目は必要に応じてヒントを開ける演習です。標準のルールでは、第5回をクリアすると第6回に進めます。

第7回「同値・集合の等号・」では、同値の二つの向き、集合の等号、解の存在と一意性を学びます。1〜9問目は Chat の案内付き、10〜13問目は必要に応じてヒントを開ける演習です。標準のルールでは、第6回をクリアすると第7回に進めます。

第8回「数学的帰納法」では、基底と帰納段階、有限和、不等式の帰納法、強い帰納法を学びます。1〜7問目は Chat の案内付き、8〜10問目は必要に応じてヒントを開ける演習です。標準のルールでは、第7回をクリアすると第8回に進めます。

第9回「反例と『証明になっていない』の見分け方」では、全称命題を反例で否定し、仮定・含意の向き・存在と一意性を確かめます。1〜8問目は Chat の案内付き、9〜12問目は必要に応じてヒントを開ける演習です。標準のルールでは、第8回をクリアすると第9回に進めます。

第10回「証明を読みやすく書く」では、変数の型と役割を明確にし、`have` と `calc` で証明の途中の根拠を示します。1〜6問目は Chat の案内付き、7〜9問目は必要に応じてヒントを開ける演習です。標準のルールでは、第9回をクリアすると第10回に進めます。

第11回「証明を作るための実践手順」では、仮定と結論を整理し、整除関係、相加平均と相乗平均、等式から共通の因子を消せる条件を調べます。1〜6問目は Chat の案内付き、7〜10問目は必要に応じてヒントを開ける演習です。標準のルールでは、第10回をクリアすると第11回に進めます。

第12回「数学書の読み進め方」では、命題と証明の方針を読み分け、定義の例を作り、仮定が使われる箇所を確かめます。1〜4問目は Chat の案内付き、5〜7問目は必要に応じてヒントを開ける演習です。標準のルールでは、第11回をクリアすると第12回に進めます。

第13回「総合演習」では、整除性、平方、集合、有限和、無理数、連立一次方程式などの全11問に取り組み、第I巻で学んだ証明方法から各問題に合うものを選びます。全問のヒントは任意表示です。1〜5問目には手順を確かめるヒント、6〜11問目には方針を考える手がかりがあります。標準のルールでは、第12回をクリアすると第13回に進めます。

1問版を遊んだブラウザでも、3問版の進捗はレベル1から記録されます。

## Windows 11からローカルで遊ぶ

WSL2（Ubuntu）のターミナルで作業します。WSL2 が未導入の場合は、管理者権限の PowerShell で `wsl --install -d Ubuntu` を実行し、Ubuntu の初期設定を済ませてください。 [WSL のインストール手順](https://learn.microsoft.com/ja-jp/windows/wsl/install)

Ubuntu では `sudo apt update` と `sudo apt install -y git curl` を実行し、`elan` と `nvm` を導入します。ターミナルを開き直して `nvm install 22.23.2` を実行すると、確認済みの Node.js と npm を使えます。 [elan の導入手順](https://github.com/leanprover/elan#installation) · [nvm の導入手順](https://github.com/nvm-sh/nvm#installing-and-updating)

1. `even_game` フォルダーを開いて依存関係を取得します。GameServer に Raw code 用のパッチを適用してからビルドします。`lean-toolchain` で指定した Lean 4.35.0 は、初回実行時に elan が取得します。

   ```bash
   cd even_game
   lake exe cache get Mathlib.Tactic.NormNum Mathlib.Tactic.Ring Mathlib.Basic.Real.Basic \
     Mathlib.Tactic.Linarith Mathlib.Tactic.Positivity Mathlib.Tactic.Push \
     Mathlib.Algebra.Ring.Int.Parity Mathlib.Data.Set.Defs Mathlib.Tactic.Contrapose \
     Mathlib.Data.Nat.Prime.Basic Mathlib.Data.Nat.Prime.Infinite Mathlib.Tactic.ApplyAt \
     Mathlib.NumberTheory.Real.Irrational Mathlib.Basic.ExistsUnique \
     Mathlib.Data.Set.Basic Mathlib.Tactic.FieldSimp Mathlib.Tactic.NormNum.BigOperators \
     Mathlib.Topology.Continuous Mathlib.Topology.MetricSpace.Pseudo.Defs
   git -C .lake/packages/GameServer apply "$PWD/patches/gameserver-raw-bullet-goals.patch"
   lake build
   lake build GameServer
   ```

   ゲーム用の Mathlib キャッシュは、この手順で依存モジュールに絞って取得します。Lean は起動時にキャッシュ内の参照索引も読み込むため、Mathlib 全体のビルドキャッシュを入れると、証明判定がメモリ不足でタイムアウトすることがあります。

2. 同じ親フォルダーに Lean4Game の `v4.35.0` を用意し、起動します。初回はリポジトリを取得し、Raw code のゴール表示と記号入力、Theorems の定理名表示に対応するパッチを適用してから画面をビルドします。メモリ使用量を抑えるため、ビルド済みの画面を Vite のプレビューで配信します。

   ```bash
   cd ..
   git clone --branch v4.35.0 --depth 1 https://github.com/leanprover-community/lean4game.git leangame
   cd leangame
   git apply ../even_game/patches/lean4game-raw-goals.patch
   git apply ../even_game/patches/lean4game-raw-unicode.patch
   git apply ../even_game/patches/lean4game-raw-caret.patch
   git apply ../even_game/patches/lean4game-raw-bullet-goals.patch
   git apply ../even_game/patches/lean4game-theorem-names.patch
   CYPRESS_INSTALL_BINARY=0 npm ci
   npm run build:client
   HOST=127.0.0.1 LEAN_NUM_THREADS=2 npm exec -- concurrently --kill-others \
     "npm run start:server" \
     "npm --workspace client run preview -- --host 127.0.0.1 --port 3000 --strictPort"
   ```

3. Windows のブラウザで [ゲームを開く](http://localhost:3000/g/local/even_game)。または [第1回「偶数」を直接開く](http://localhost:3000/g/local/even_game/even/1)。フォルダー名を変えた場合は URL の `even_game` も変更してください。終了するときはサーバーを起動したターミナルで `Ctrl+C` を押します。

既存のローカル環境を更新する場合は、未適用のパッチを上の手順で追加します。`leangame` 側にパッチを追加した場合は `npm run build:client` を実行します。GameServer 側にパッチを追加した場合は `even_game` で `lake build` と `lake build GameServer` を実行します。ビルド後にブラウザを再読み込みします。

Chat の説明を読みながら、`Typewriter` の証明欄に `by` の後に続くタクティクを書き、`Enter` または `Execute` で実行します。初回は Lean の起動後に入力欄が有効になります。ゴールがすべて解消され、Lean のエラーと警告がなくなるとクリアです。入力したステップをやり直すには `Retry` を使います。ゲームの教材とクリアメッセージは日本語です。Lean4Game の共通ボタンや Lean の診断には英語が表示されます。

`have … := by` や `calc` のように一手が複数行になるときは、Typewriter で Ctrl+Enter を押して改行し、内側の証明を字下げして書きます。書き終わったら Enter でまとめて実行します。

`Theorems` の一覧には、`pow_two` のように証明で使う Lean の名前が表示されます。名前をクリックすると、日本語の説明と定理の型を確認できます。

`Raw code` では複数行の証明をまとめて編集できます。カーソルを動かすと、その位置までに終わったタクティクのゴールと仮定が `Active Goal` に表示されます。たとえば2行目の先頭では、1行目の実行後の状態が表示されます。`·` でゴールごとに証明を分けた場合も、`· intro h` の直後や、字下げして続きを書いた行の末尾で、そのゴールと現在の仮定を確認できます。Lean の診断はゴールの下に表示されます。

Raw code でも Typewriter と同じ記号入力を使えます。たとえば `\<>` と打つと `⟨⟩` が入り、カーソルが括弧の間に移動します。

## 問題を追加する

1. `Game/Levels/Even/L04_問題名.lean` を作り、`import Game.Topics.Even` に続けて `World "even"`、`Level 4`、`Title` を指定します。同じワールドのレベル番号は `1` から連番にします。
2. `Introduction` に説明を書きます。証明の途中で Chat に案内を出す場合は、`Statement` の証明内で `Hint` を使います。複数のレベルで共有する定義や補題は専用モジュールに置いて、必要なレベルから `import` します。偶数の定義は `Game/Topics/Even.lean` にあります。
3. `Statement 問題名 … := by` に命題と教材作成者用の完全な証明を書き、`Conclusion` にクリア時の文章を書きます。`Statement` の証明はプレイヤーの初期入力欄には表示されません。必要なタクティクは `Game/Doc/Tactics.lean` の `TacticDoc` で説明し、最初に使うレベルで `NewTactic` で解放します。
4. ワールドの集約ファイル `Game/Levels/Even.lean` に新しいレベルの `import` を追加し、`lake build` を実行します。開いたままのゲームはページを再読み込みします。

新しいワールドを追加する場合は `Game/Levels/<ワールドID>/` にレベルを作り、`Game/Levels/<ワールドID>.lean` から順に読み込みます。集約ファイルに `World`、`Title`、`Introduction` を指定し、`Game.lean` の `MakeGame` より前で集約ファイルを読み込んでください。

## バージョンと公式資料

- テンプレートは GameSkeleton のコミット `82ac89ab727e5149d19ac1c3e899d7d3e9378fef` を使用しています。[GameSkeleton のソース](https://github.com/hhu-adam/GameSkeleton/tree/82ac89ab727e5149d19ac1c3e899d7d3e9378fef)
- Lean、Mathlib、Lean4Game は `v4.35.0` に合わせています。`lake-manifest.json` が Mathlib と GameServer の取得コミットを固定します。[ローカル起動](https://github.com/leanprover-community/lean4game/blob/v4.35.0/doc/game/running_locally.md) · [ゲームの作成](https://github.com/leanprover-community/lean4game/blob/v4.35.0/doc/game/create_game.md)
