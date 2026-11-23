import Game.Levels.Even.L01_EvenEighteen
import Game.Levels.Even.L02_EvenSquare
import Game.Levels.Even.L03_EvenMul
import Game.Levels.Even.L04_OddMinusOne

World "even"
Title "偶数"

Introduction "
第1回では、18が偶数であることから始め、偶数の2乗や、偶数と整数の積を調べます。最後に奇数を二通りの式で表します。

- **定義**は言葉の意味を決めます。Lean では `def IsEven` が、整数が偶数であるという意味を定めます。
- **命題**は真偽を問える主張です。証明した主張は役割に応じて**定理**、途中で使う**補題**、定理からすぐに従う**系**と呼ばれます。
- ゲームでは `Statement` の直後に証明する命題が表示されます。仮定に書かれた事実を使い、残りの結論をゴールとして示します。

標準ルールでは、これまでに開放されたタクティクと定理を使います。Tactics と Theorems で確認できます。今いる問題で初めて使う操作には Chat に説明があります。
"

Conclusion "第1回「偶数」クリア。偶数を表すには、2を掛けると元の数になる整数を一つ示せば十分です。"
