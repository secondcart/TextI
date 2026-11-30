import Game.Levels.Even
import Game.Levels.LogicMultiples
import Game.Levels.Quantifiers
import Game.Levels.ParityInequalitiesSets
import Game.Levels.ContrapositionParity
import Game.Levels.ContradictionIrrationality
import Game.Levels.EquivalenceSets
import Game.Levels.ExistenceUniqueness
import Game.Levels.Induction
import Game.Levels.Counterexamples
import Game.Levels.ReadableProofs
import Game.Levels.ProofPlanning
import Game.Levels.ReadingMathematics
import Game.Levels.ComprehensiveReview
Title "Lean 4で学ぶ数学の証明"

Introduction "
### Lean 4とは

Lean 4（リーン・フォー）は、プログラミング言語であると同時に、数学の証明をコンピュータで確認するための「証明支援系」でもあります。
数学では、定義やすでに分かっている事実を根拠として、ある主張が成り立つ理由を論理的に示します。これを証明といいます。
Lean 4では、数学的な命題とその証明を専用の言語で書きます。Leanは、その命題が正しく証明されているかを確認します。
ただし、Leanが証明を受け付けたことと、その数学的な意味を自分で理解したことは同じではありません。
このゲームでは、何を証明しているのか、なぜその操作で証明が進むのかを考えながら学習していきます。

### 例: 18が偶数であることを証明する

まず、「18は偶数である」という主張を考えてみましょう。
整数 `n` が偶数であるとは、ある整数 `k` が存在して `n = 2 * k` と表せることをいいます。

18については、18=2×9
であり、9は整数です。したがって、18は偶数です。
ここで重要なのは、単に2倍の形に書けることではありません。2を掛ける相手が整数であることまで確認する必要があります。

Leanでも同じ考え方で証明します。
まず、偶数という定義を展開して、
「ある整数 (k) が存在して、(18=2k) となる」
という形にします。
次に、その整数として9を指定し、最後に等式が成立することを確かめます。
これをLeanでどのように書くかは、第1回で詳しく学びます。

### 証明画面の見方

ゲームでは、証明の進行状況を画面上で確認しながら問題を解きます。
- ゴール（Goal）：現在、証明する必要がある命題です。記号 ⊢ の右側に表示されます。
- 変数と仮定：⊢ の上には、証明に登場する変数や、使ってよい仮定が表示されます。
- Typewriter：証明を進めるための命令（タクティク）を入力する場所です。
- Chat：問題の説明やヒントが表示されます。
証明を進めると、ゴールや仮定が変化します。
例えば、ある命題を二つの条件に分けて証明すると、ゴールが二つになることがあります。逆に、必要な証明が完了すると、ゴールがなくなります。
このゲームでは Typewriter を使い、タクティクを1行ずつ実行します。複数のゴールが生じたときは先頭から順に証明します。入れ子の証明では途中のゴールが表示されないことがあるため、`·` などで枝を作らない書き方を採用しています。これは Lean 4 自体の制約ではなく、ゲームの画面に合わせた学習方法です。
最初は画面のすべてを理解する必要はありません。第1回で実際に操作しながら学んでいきましょう。
入力したコードでエラーが出たときには、ゴール、仮定、コード、エラーメッセージを確認してください。

### このゲームの進め方

このゲームは、高校数学を学んだ人が、大学数学の証明を基礎から学べるように作られています。

全14回を通じて、数学の定義、論理、直接証明、対偶、背理法、同値、存在と一意性、数学的帰納法などを学びます。
各回では、必要な数学の知識を説明し、それをLean 4でどのように表現するかを学んだうえで、練習問題に取り組みます。
最初は説明や証明例を参考にしながら進め、慣れてきたら自分で証明の方針を考える問題にも挑戦します。
別の教科書を持っていなくても学習を始められるよう、必要な知識はゲーム内で説明していきます。
大切なのは、命令を暗記することではなく、数学的な証明の考え方を理解し、それをLean 4で表現できるようになることです。

それでは、第1回「偶数」を選んで、最初の証明に挑戦しましょう。

### 学習目標とクリアの違い
導入問題では指定された考え方を練習します。自力演習では、学んだ範囲で数学的に正しい別解も歓迎します。`ring` や `omega` などは定型的な計算を任せる道具ですが、何を証明するか、どの事実が決め手かは自分で考えましょう。

ヒントを読む前に、仮定・結論・必要な定義・証人や途中式・つなぎ方を短く整理してください。クリア後には、見本を閉じて紙でも証明を再現し、各行の根拠を説明できるか確かめましょう。コードを受理されたことと、これらの理解確認は別です。

### 操作ボタンの英語
Execute（実行）、Retry（この手からやり直す）、Next hint（次のヒント）を使えます。エラーが出たときは実際に渡した証明の型と、ゴールが求める型を比べましょう。`unknown identifier` は名前や使用できる範囲、`type mismatch` は証明の型とゴールの違い、`no goals to be solved` はすでにゴールが閉じていないかを確認します。ゲームで未解放の定理やタクティクと表示されたら Theorems・Tactics の一覧を確かめます。ゴールが見当たらないだけでなく、クリア表示が出たことも確認してください。
"

Conclusion "全14回をクリアしました。Leanのコードだけでなく、数学的な証明の方針や各行の根拠も振り返ってみましょう。"

Info "証明を進めるときは、まずゴール（示すべき主張）と仮定を確認してください。Chatには説明やヒント、TacticsとTheoremsには使える操作や定理が表示されます。Leanの診断に迷ったときは、最後に実行した一手とゴールの変化を確かめましょう。"

Languages "en"
CaptionShort "数学の証明を基礎から学ぶ"
CaptionLong "高校数学を出発点に、定義・論理・証明方法を学びながらLean 4で実際に証明を書くゲームです。"
Dependency even → LogicMultiples → Quantifiers → ParityInequalitiesSets → ContrapositionParity → ContradictionIrrationality → EquivalenceSets → ExistenceUniqueness → Induction → Counterexamples → ReadableProofs → ProofPlanning → ReadingMathematics → ComprehensiveReview

MakeGame
