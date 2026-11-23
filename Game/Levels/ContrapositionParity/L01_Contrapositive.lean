import Game.Doc.ContrapositionParity

World "ContrapositionParity"
Level 1
Title "含意とその対偶"

Introduction "
### 仮定と結論を入れ替えて否定する
`P → Q` は「`P` が成り立てば `Q` が成り立つ」という命題です。その**対偶**は `¬ Q → ¬ P` です。右側にあった `Q` を否定して仮定に、左側にあった `P` を否定して結論にします。ここでは `↔` の左右を結ぶ二つの向きをそれぞれ証明し、もとの含意と対偶が同値であることを示します。

### 否定と矛盾
Lean で `¬ Q` は `Q → False` と同じ意味です。`Q` と `¬ Q` の証明がそろうと、`False`、つまり矛盾が得られます。**背理法**では、示したい命題を否定する仮定を置き、そこから矛盾を示します。Lean の `by_contra` でこの仮定を置けます。

この教材では、任意の命題 `Q` について `Q ∨ ¬ Q` が成り立つという**排中律**を認めます。これを認めるのが古典論理です。右から左の証明で `¬ Q` が矛盾を生むと分かれば、排中律により `Q` が成り立ちます。左から右では `¬ P` が結論なので、`P` を仮定して `False` を導くだけで結論が得られます。
"

/-- `P → Q` が成り立つことと、その対偶 `¬ Q → ¬ P` が成り立つことは同値だと示してください。 -/
Statement (P Q : Prop) :
    (P → Q) ↔ (¬ Q → ¬ P) := by
  Hint "`constructor` で、もとの含意から対偶を示す向きと、対偶からもとの含意を示す向きに分けましょう。"
  constructor
  · Hint "まず左から右です。`¬ {P}` は `{P} → False` なので、`intro hpq hnq hp` で `{P} → {Q}`、`¬ {Q}`、`{P}` の証明を順に受け取れます。"
    intro hpq hnq hp
    Hint "`{hpq} {hp}` で `{Q}` の証明が得られます。そこに `{hnq}` を使うと矛盾するので、`exact {hnq} ({hpq} {hp})` と書けます。"
    exact hnq (hpq hp)
  · Hint "次は右から左です。`intro hcontra hp` で、対偶と `{P}` の証明を受け取ります。"
    intro hcontra hp
    Hint "ゴールは `{Q}` です。`by_contra hnq` を使うと、`hnq : ¬ {Q}` を仮定して `False` を示すゴールに変わります。"
    by_contra hnq
    Hint "対偶である `{hcontra}` に `{hnq}` を渡すと `¬ {P}` の証明になります。`{hp}` と矛盾するので、`exact ({hcontra} {hnq}) {hp}` と書きましょう。"
    exact (hcontra hnq) hp

NewTactic by_contra

Conclusion "
### 紙に書く証明
> `P → Q` を仮定する。`Q` が偽のとき `P` が真なら、含意から `Q` が真になり矛盾する。よって `¬ Q → ¬ P` が成り立つ。逆に `¬ Q → ¬ P` を仮定する。`P` が真のとき `Q` が偽なら、対偶の仮定から `P` が偽になり矛盾する。したがって `Q` が真である。

後半で `Q` が偽の可能性を除いて `Q` を得る箇所が、排中律を使う背理法に対応します。
"
