# Wie weit führen die symmetrischen Bauernzüge beim Beweis des Schachremis?

Der Ausgang bei perfektem Spiel aus der normalen Grundstellung ist offen. Nach **1. e3 e6** gibt es jetzt zwei konkrete Wege zu einem vollständigen Remisbeweis für diese Eröffnung. Hält Schwarz nach **jedem** der 30 zweiten weißen Züge mit **…c5** mindestens Remis, dann können **beide** Seiten nach 1. e3 e6 mindestens Remis halten. Der gleiche Satz gilt mit **…g5**. Für a5, b5, d5, f5 und h5 gibt es legale weiße Züge, nach denen der betreffende Doppelschritt regelwidrig wäre. Der e-Bauer steht bereits auf e6. Lean prüft die beiden Folgerungen und die sieben verschiedenen Kandidaten.

Weiß kann eine nachgewiesene schwarze c5-Verteidigung so nutzen. Weiß spielt **2. c3** und nach dem schwarzen Zug **3. c4**. Nach Farbtausch und Spiegelung der Reihen ergibt sich dieselbe spielrelevante Stellung wie nach einem weißen Zweitzug und **…c5**. Der abschließende Bauernzug setzt den Halbzugzähler zurück. Der formale Beweis berücksichtigt die Vorgeschichte, die Rochaderechte und wirksame en-passant-Rechte. Verwendet man diese lokale Folgerung zusammen mit den 19 bereits beschriebenen Bedingungen für **…e5**, erhält man die offizielle Remisbehauptung aus der Grundstellung.

## Eine gemeinsame Stellung nach acht Zugpaaren

Man kann beim weißen Bauern-Einzelschritt auch den entsprechenden schwarzen Einzelschritt vorsehen und diesen einen Fall in die nächste Stellung verschieben. Auf die anderen weißen Züge bleibt jeweils der festgelegte schwarze Doppelschritt zu prüfen. Der Satz `ChessPawnChain.chain` lässt diese Argumentation beliebig oft hintereinander zu, sofern die zugehörigen Zugprüfungen und Nichtverlustnachweise vorliegen.

Auf einer Route spielen beide Farben ihre Bauern in der Reihenfolge **a, f, h, b, g, c, d, e** ein Feld vor. In jedem der acht Schritte sind der Reihe nach **19, 18, 17, 16, 16, 16, 15 und 22** abweichende weiße Züge zu behandeln. Insgesamt sind das **139** verbleibende Stellungen. Wenn Schwarz in jeder dieser Stellungen nach dem vorgesehenen Doppelschritt mindestens Remis hält und die gemeinsame Stellung nach dem achten Zugpaar remis ist, folgt das Remis der Grundstellung. Lean prüft die Zahl der Fälle und die Folgerung für das vollständige Spiel. Jede einzelne Abweichung steht für eine Stellung mit frei wählbaren weiteren Zügen beider Seiten.

Eine zweite Route beginnt wie bisher mit **1. e3 e6**. Beide spielen die Bauern in der Reihenfolge **e, g, f, h, c, d, a, b**. Sie führt mit **200** zu prüfenden Abweichungen zum gleichen Brett. In der Endstellung stehen alle 32 Figuren und Bauern auf dem Brett. Weiß ist am Zug. Beide Seiten besitzen beide Rochaderechte. Der Halbzugzähler steht auf null. Das Modul `ChessChainEndpoint` verknüpft beide Routen mit demselben frischen Spielzustand. Seine FEN lautet

```text
rnbqkbnr/8/pppppppp/8/8/PPPPPPPP/8/RNBQKBNR w KQkq - 0 9
```

## Welche Routen tatsächlich scheitern

Ein unabhängiges Python- und ein C++-Programm haben alle 1.024 Kombinationen aus bereits vorgerückten Bauernpaaren und der nächsten Bauernlinie geprüft. Bei 800 passen die legalen Züge und die farbvertauschten Folgestellungen zusammen. Daraus entstehen 12.026 vollständige Reihenfolgen durch die acht Bauernlinien. In der Tiefe eins prüft Lean alle 56 Kombinationen aus der zuerst und der als Nächstes gewählten Linie. 49 sind gültig. Für die beiden ausgeschriebenen Routen prüft Lean alle acht Übergänge.

In den 18.192 abweichenden Zugfolgen haben zwei getrennte Mattsuchen geprüft, ob Weiß ein Matt in bis zu fünf eigenen Zügen erzwingen kann. Sie finden 36 weiße Gewinne. In 20 Fällen reicht ein Zug, in 16 Fällen braucht Weiß zwei. Für alle 36 enthält das Paket einen Lean-Beweis des Gewinns in der vollständigen Partie ab der jeweiligen Stellung.

Beispielsweise folgt nach **1. h3 h6 2. e3 f5** zwingend ein Matt, wenn Weiß **3. Dh5+** spielt. Auf die einzige Antwort **3. … g6** folgt **4. Dxg6#**. Damit scheidet für diese Stellung die vorgeschlagene feste Antwort **…f5** aus. Insgesamt scheitern 28 Übergänge und damit 2.616 der 12.026 Reihenfolgen. 9.410 passieren diesen Test. Unter diesen hat die oben angegebene Route mit 139 Verpflichtungen den kleinsten Umfang. Längere Mattzwänge und andere Gewinnstrategien bleiben möglich.

## Stand der direkten Schachrechnungen

- Für alle 139 Stellungen der kurzen Route finden die beiden Suchprogramme bis zu **7** weiteren weißen Zügen keinen erzwungenen weißen Mattgewinn. Auch für Schwarz ist in keiner der 139 Stellungen innerhalb von sechs eigenen Zügen ein Matt erzwingbar.
- Für die Stellung mit allen Bauern auf der dritten beziehungsweise sechsten Reihe findet sich für keine Seite ein erzwungenes Matt innerhalb von **8** weiteren eigenen Zügen.
- Für die 60 Stellungen nach **1. e3 e6**, einem beliebigen zweiten weißen Zug und festem **…c5** oder **…g5** schließen beide Implementierungen einen weißen Mattzwang für **6** weitere weiße Züge aus.
- Nach **1. e3 e6** darf Schwarz auf **jeden** der 30 weißen Zweitzüge auch **2. … Sf6** spielen. Dieser einzige Springerzug hält bis einschließlich des neunten weißen Zuges gegen Matt. Anschließend hängen die schwarzen Züge von der gegnerischen Fortsetzung ab. Für alle 30 Eingaben liegen die überprüften Suchresultate vor. Lean gleicht ihre Brettdarstellungen mit den aus der Grundstellung tatsächlich erreichten Positionen ab. Für **2. Ke2** und **2. a3** wurde **…Sf6** zusätzlich bis einschließlich des zehnten weißen Zuges geprüft. Für die übrigen 28 weißen Zweitzüge endet der Nachweis beim neunten Zug. Der frühere Nachweis für Weiß bis einschließlich des neunten schwarzen Zuges bleibt verfügbar.
- Der Versuch, den vollständigen Spielwert des gemeinsamen Endpunkts oder den neuen binären Remistest direkt zu berechnen, erreichte die vorgegebene Rechengrenze. Der Endpunkt und die unbeschränkten Nichtverluststrategien für die Seitenstellungen bleiben offen.

In den 18.192 Seitenstellungen wurde auch nach einem erzwungenen schwarzen Matt in bis zu **4** weiteren schwarzen Zügen gesucht. Es fand sich keines.

Die numerischen Mattausschlüsse sind endliche Suchen mit zwei unabhängigen legalen Zuggeneratoren. Die Lean-Beweise für die strukturellen Folgerungen und die konkreten Mattgewinne sind separat reproduzierbar. [Vergleichsstellungen und die optimale Liste von 28 Antworten](Vergleichsstellungen.md) · [Quellen, Zähldaten, Mattbelege und Prüfanleitung](Belege.zip) · [Maschinenlesbare Ergebnisse](Suchergebnisse.json) · [Offizielle Aufgabenstellung](https://lefttosolve.com/p/wp-first-move-advantage-in-chess/agent.txt)
