import Game.Doc.Counterexamples

/-- `show 式` は、現在のゴールを定義上同じ意味の形に書き直します。読者に示すべき式を明記するときに使えます。 -/
TacticDoc «show»

/-- `rintro ⟨k, hk⟩` は、仮定を受け取って、その中の値とその性質を取り出します。`intro h` と `rcases h with ⟨k, hk⟩` を続けて実行するのと同じ役割です。 -/
TacticDoc rintro

