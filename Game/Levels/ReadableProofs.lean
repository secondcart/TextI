import Game.Levels.ReadableProofs.L01_ExplicitTypes
import Game.Levels.ReadableProofs.L02_SeparateWitnesses
import Game.Levels.ReadableProofs.L03_EvenAddCalc
import Game.Levels.ReadableProofs.L04_SquareInequalityCalc
import Game.Levels.ReadableProofs.L05_ProductOfMultiplesThree
import Game.Levels.ReadableProofs.L06_DependentWitness
import Game.Levels.ReadableProofs.L07_RewriteEvenSum
import Game.Levels.ReadableProofs.L08_RepairOddSum
import Game.Levels.ReadableProofs.L09_ThreeMultiplesProduct

World "ReadableProofs"
Title "証明を読みやすく書く"

Introduction "
第11回では、読んだ人が各行の根拠をたどれるように証明を書きます。整数や実数の型、変数をどの仮定から取り出したか、得られた式をどの順序で使うかを明確にします。`have` は途中で得た事実に名前を付け、`show` は目標を明示し、`rw` と `ring` を分けると式変形の根拠を追えます。通常の Lean の `calc` も式をつなぐ構文ですが、ゲームでは入れ子のゴールが表示されない場合があるため使用しません。

紙の証明で「明らか」と書くときは、読み手が省いた理由を補えるか考えます。Lean の `omega` や `nlinarith` も、計算を一手にまとめます。決め手になる等式を先に `obtain` で示し、定型的な計算をタクティクに任せると、方針が読めます。

1〜6問目は Chat の案内に沿って進めます。7〜9問目は、偶数と奇数の和や3の倍数の積を題材に、読みやすい変数名と途中式を考える演習です。ヒントは必要なときに開けます。
"

Conclusion "第11回をクリアしました。変数の型と役割を確認し、途中の事実に名前を付け、等式や不等式を根拠付きでつなげました。

第3問の証明をコードなしで書き、各行の根拠を明記しましょう。第10回の診断課題では、a=2k、b=2l と別々の証人を取る必要がありました。k と l が異なる値でなければならないという意味ではなく、同じ値と決めつけてはいけないという意味です。"
