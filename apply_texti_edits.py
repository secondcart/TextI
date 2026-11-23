#!/usr/bin/env python3
# TextI: 第1回着手前のテキスト整備。外部ライブラリ不要。
# 使い方: このファイルをTextIのルートに置き `python apply_texti_edits.py`
from pathlib import Path
from datetime import datetime
import re
import sys

ROOT = Path(__file__).resolve().parent
GAME = ROOT / "Game.lean"
README = ROOT / "README.md"
TACTICS = ROOT / "Game" / "Doc" / "Tactics.lean"
POLICY = ROOT / "docs" / "教材執筆方針.md"

# 同梱ファイルは、元のファイル名を変えずに取り込みます。
new_game_path = ROOT / "TextI_Game.lean.new"
new_header_path = ROOT / "README_冒頭差し替え案.md"
new_policy_path = ROOT / "教材執筆方針.md"

for path in [GAME,README,TACTICS,new_game_path,new_header_path,new_policy_path]:
    if not path.is_file():
        sys.exit(f"必要なファイルがありません: {path}")

game_old = GAME.read_text(encoding="utf-8")
readme_old = README.read_text(encoding="utf-8")
tactics_old = TACTICS.read_text(encoding="utf-8")

# ファイルが想定していた公開版と異なるなら、上書きせず中止する。
checks = [
    ('Game.leanのタイトル','Title "第I巻"' in game_old),
    ('Game.leanの導入','### Lean 4と数学の証明' in game_old),
    ('Game.leanのまとめ','Conclusion "第1回から第14回までの証明をクリアし、第I巻の学習を終えました。"' in game_old),
    ('READMEのローカル起動手順','## Windows 11からローカルで遊ぶ' in readme_old),
    ('READMEの古い第1回説明','第1回「偶数」では、18が偶数であること' in readme_old),
    ('introの説明', '`intro hp` は、「もし `P` ならば」というゴール' in tactics_old),
]
for label, ok in checks:
    if not ok:
        sys.exit(f"元ファイルに変更があり、今回は安全に適用できません: {label}。既存ファイルは変更していません。")

# ゲーム本体は、インポートとDependencyを維持してIntroductionなどだけ編集する。
game_new = new_game_path.read_text(encoding="utf-8")
assert [x.strip() for x in game_new.splitlines() if x.startswith('import ')] == [x.strip() for x in game_old.splitlines() if x.startswith('import ')]
assert next(x for x in game_new.splitlines() if x.startswith('Dependency ')) == next(x for x in game_old.splitlines() if x.startswith('Dependency '))
assert game_new.strip().endswith('MakeGame')

# READMEの起動手順・既存パッチ手順は残し、冒頭の古い問題数を差し替える。
idx=readme_old.index('## Windows 11からローカルで遊ぶ')
readme_new=new_header_path.read_text(encoding="utf-8") + readme_old[idx:]
readme_new = readme_new.replace('`Game/Levels/Even/L04_問題名.lean` を作り、`import Game.Topics.Even` に続けて `World "even"`、`Level 4`', '`Game/Levels/Even/L05_問題名.lean` を作り、`import Game.Topics.Even` に続けて `World "even"`、`Level 5`')

# 共通タクティク資料の誤解しやすい記述だけ修正。
old_intro='/-- `intro hp` は、「もし `P` ならば」というゴールで、使用できる仮定 `hp : P` を受け取ります。残りのゴールは、示したい結論になります。 -/'
new_intro='/-- `intro` は、ゴールの冒頭にある全称量化や含意を導入します。例えば `P → Q` を示すときの `intro hp` は仮定 `hp : P` を追加してゴールを `Q` にします。`∀ x, R x` を示すときの `intro x` は任意の `x` を取り、ゴールを `R x` にします。 -/'
if tactics_old.count(old_intro)!=1:
    sys.exit('Tactics.leanのintro説明が予想と異なります。変更していません。')
tactics_new=tactics_old.replace(old_intro,new_intro)

stamp=datetime.now().strftime('%Y%m%d_%H%M%S')
files=[(GAME,game_new),(README,readme_new),(TACTICS,tactics_new),(POLICY,new_policy_path.read_text(encoding='utf-8'))]
for path, content in files:
    if path.exists():
        backup=path.with_name(path.name+f'.before_texti_{stamp}.bak')
        backup.write_bytes(path.read_bytes())
        print('Backup:',backup.relative_to(ROOT))
    path.parent.mkdir(parents=True,exist_ok=True)
    path.write_text(content,encoding='utf-8')
    print('Updated:',path.relative_to(ROOT))
print('完了。`lake build` はこのスクリプトでは実行していません。')
