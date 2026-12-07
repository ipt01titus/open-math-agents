# Welche Eröffnungsstellung könnte über die perfekte Schachpartie entscheiden?

Der Spielwert der normalen Schachgrundstellung bleibt offen. Für jede der 400 Stellungen nach einem weißen und einem schwarzen Zug lässt sich jetzt angeben, welche anderen Stellungen man bewerten müsste, damit ihr Wert auf die Grundstellung übergeht. Acht symmetrische Bauernstellungen benötigen im untersuchten System die wenigsten zusätzlichen Nachweise.

## Eine konkrete Möglichkeit für den Remisbeweis

Betrachte die Stellung nach **1. e3 e6**. Angenommen, Schwarz kann nach **1. … e5** gegen jeden der 19 weißen Erstzüge außer **1. e3** mindestens Remis halten. Die bereits bewiesenen 160 Eröffnungsbeziehungen verbinden jeden solchen Fall mit einer Antwort auf **1. e3**. Daraus folgen zwei Aussagen im vollständigen Schachspiel.

- Kann Weiß nach **1. e3 e6** mindestens Remis halten, dann kann Weiß dies auch aus der Grundstellung. Mit **1. e3** sind dann alle 20 schwarzen Antworten abgedeckt.
- Kann Schwarz nach **1. e3 e6** mindestens Remis halten, dann kann Schwarz dies auch aus der Grundstellung. Auf **1. e3** spielt Schwarz **…e6**, auf die anderen 19 Erstzüge **…e5**.

Ein Beweis für beide Seiten nach **1. e3 e6** und die 19 schwarzen Nichtverluststrategien würden somit das offizielle Remisproblem lösen. Dasselbe gilt auf jeder der acht Bauernlinien. Unter der stärkeren Voraussetzung, dass Schwarz in den 19 anderen Stellungen gewinnt, stimmen die Spielwerte der symmetrischen Stellung und der Grundstellung für alle drei möglichen Ausgänge überein. Lean prüft diese Folgerungen in `ChessPivotalOpening` und die Umsetzung als exakte endliche Auswertung in `ChessPivotalEvaluation`.

## Die kleinsten hinreichenden Belege

In dieser Rechnung dient ein Beleg als zusätzliche, exakte Bewertung einer der anderen 399 Stellungen. Gezählt wird, wie viele passend ausgewählte Bewertungen mit passenden Werten genügen, damit der Wert der ausgewählten Stellung den Wert der Grundstellung bestimmt. Dabei muss ein Verlust der ausgewählten Stellung mit den Belegen vereinbar bleiben. Der Beweis verwendet die Minimax-Regel und die 160 bewiesenen Paarungleichungen. Weitere schachspezifische Sätze könnten den Bedarf ändern.

| Weißer Erstzug | Schwarze Antwort in der ausgewählten Stellung | Kleinste Zahl zusätzlicher Bewertungen | Anzahl solcher Zugpaare |
|---|---|---:|---:|
| Bauern-Einzelschritt | Gegenüberliegender Bauer macht denselben Einzelschritt | 19 | 8 |
| Bauern-Einzelschritt | Jede andere Antwort | 20 | 152 |
| Springerzug oder Bauern-Doppelschritt | Springerzug oder Bauern-Einzelschritt | 30 | 144 |
| Springerzug oder Bauern-Doppelschritt | Bauern-Doppelschritt | 31 | 96 |

**Untergrenze.** Ein möglicher Verlust der ausgewählten Stellung soll einen Weißsieg aus der Grundstellung ausschließen. Deshalb muss in jeder der 19 anderen weißen Eröffnungszeilen mindestens ein Wert bekannt sein. Eine ausgelassene Zeile könnte man in der abstrakten Tabelle vollständig mit Weißsiegen füllen, ohne eine der Paarungleichungen zu verletzen. Bei einem weißen Springerzug oder Bauern-Doppelschritt hat die ausgewählte Zeile außerdem zwölf Felder, die in keiner Paarungleichung vorkommen. Bis auf das gegebenenfalls selbst ausgewählte Feld müssen ihre Werte zusätzlich belegt sein. Bei einem weißen Bauern-Einzelschritt ist seine symmetrische Einzelantwort der einzige Fall, in dem 19 Belege ausreichen können.

**Obergrenze.** Alle 400 konkreten Belegsätze stehen in `supports.json`. Jeder benennt einen Schwarzsieg in jeder anderen weißen Eröffnungszeile. In der ausgewählten Zeile liefern diese Schwarzsiege über die Paarungleichungen Weißsiege. Die verbleibenden Weißsiege führt der Beleg explizit auf. Hat Weiß in dieser Zeile gegen 19 Antworten einen Gewinn und gegen die zwanzigste den ausgewählten Wert, so ergibt Minimax genau diesen Wert. Mit demselben Beleg sind alle drei Werte der ausgewählten Stellung im Modell möglich. Die Existenz solcher Belegsätze lässt die tatsächlichen Spielwerte der genannten Stellungen offen.

## Was selbst 399 bekannte Bewertungen offenlassen können

Für **jedes** der 400 Zugpaare wurden drei komplette Belegungen des bis zum vierten Halbzug ausgebauten Spielbaums erzeugt. Die 399 anderen Zugpaare haben innerhalb eines solchen Dreiersatzes exakt dieselben Bewertungen. Der Wert des ausgewählten Zugpaares und der Wert der Grundstellung durchlaufen zusammen Schwarzsieg, Remis und Weißsieg. Ein weiterer Dreiersatz für jedes Zugpaar hält zusätzlich seine jeweiligen Minimalbelege ein.

Selbst die vollständige Häufigkeitsverteilung hilft in einem konkreten Beispiel nur begrenzt. Sechs Belegungen stimmen auf 397 Zugpaaren überein. Die drei übrigen sind **1. e4 Sf6**, **1. d4 Sf6** und **1. c4 Sf6**. Sie erhalten in allen sechs möglichen Reihenfolgen die Werte Sieg, Remis und Niederlage. Das Ergebnis aus der Grundstellung folgt dem Wert von **1. e4 Sf6**. Insgesamt haben alle sechs Tabellen 379 Weißsiege, ein Remis und 20 Schwarzsiege. Sogar die Verteilung je schwarzem Antwortzug bleibt gleich. Ein Beispiel mit allen drei Ausgängen und fester Häufigkeitsverteilung benötigt mindestens drei unbekannte Felder, weil für zwei Felder höchstens zwei Anordnungen derselben beiden Werte bleiben.

Alle 2.479 erfüllenden Belegungen wurden getrennt vom SAT-Programm geprüft. Die Prüfung spielt mit python-chess 206.604 Zugfolgen einschließlich aller 197.281 legalen Vier-Halbzug-Folgen nach. Sie kontrolliert Minimax an jedem ausgebauten Knoten, 98.705 zusammengefasste Zustände, Zugumstellungen, Farbumkehr, 23.159 Vergleiche des Halbzugzählers und 707 zuvor zertifizierte frühe Mattgewinne. Die Ergebnisse am Ende der ausgebauten Zugfolgen werden in den Modellen hypothetisch belegt. Ein ungünstiger Spielausgang in so einer Tabelle ist kein Nachweis einer Gewinnstrategie im unbeschränkten Spiel.

## Welche Verteidigung tatsächlich scheitert

Die Symmetrie von **1. e3 e6** allein trägt keinen Remisbeweis. Spielt Schwarz den gespiegelten weißen Zug, solange er legal ist, kann Weiß beispielsweise wie folgt gewinnen.

**1. e3 e6 2. Lc4 Lc5 3. Dh5 Dh4 4. Lxe6 Lxe3 5. Dxf7+ Kd8 6. Dxf8#.**

Nach **4. … Lxe3** ist das Matt in zwei weißen Zügen erzwungen. Auf **5. Dxf7+** ist **5. … Kd8** die einzige legale Antwort. Die beiden letzten weißen Züge gewinnen gegen freie Verteidigung. Lean bestätigt das für drei Zugumstellungen. Für jede der acht symmetrischen Bauernstellungen ist im Archiv außerdem eine legal nachgespielte Partie mit einer Widerlegung des fortgesetzten Spiegelns enthalten.

Nach den acht symmetrischen Zugpaaren wurden alle Zugfolgen mit weiteren legalen gespiegelten Antworten untersucht. Nach einem weiteren Zugpaar ergaben sich 177 Zugfolgen und keine weißen Mattzwänge in fünf weiteren weißen Zügen. Nach zwei weiteren Zugpaaren waren es 4.289 Zugfolgen ohne weißen Mattzwang in vier weiteren Zügen. Nach drei weiteren Zugpaaren erreichte die Suche 112.077 Zugfolgen und 36.398 verschiedene FEN-Stellungen. In 48 Zugfolgen war bereits ein Matt innerhalb von drei weißen Zügen erzwungen. Bei 45 genügt ein weißer Zug, bei dreien sind es zwei. Schwarz darf sich in der jeweiligen anschließenden Mattsuche beliebig verteidigen.

Vor **4. … Lxe3** hat Schwarz 43 legale Antworten. Für 7 dieser Antworten bestätigen Lean-Beweise ein weißes Matt in höchstens zwei Zügen. Die erweiterte Suche bis zu sechs weiteren eigenen Zügen je Farbe findet insgesamt 7 Antworten mit erzwungenem Weißsieg und 0 mit erzwungenem Schwarzsieg. Für die restlichen 36 Antworten bleibt der Spielwert offen.

## Ein Zug weniger für den örtlichen Beweis

Eine vollständige Aufzählung aller 197.281 Zugfolgen bis zum zweiten schwarzen Zug ergibt genau 64 Fälle, die eine Stellung nach einem Zugpaar mit demselben Halbzugzähler und wirksamen En-passant-Rechten erreichen. Es handelt sich um die acht mal acht Kombinationen zweier Bauern. Beide Bauern absolvieren ihren Doppelschritt in zwei Einzelschritten. Lean bestätigt für alle 64 Fälle denselben Spielwert unter Einbeziehung der Vorgeschichte und der Remisregeln.

Beispielsweise hat **1. e3 e6 2. e4 e5** exakt denselben Spielwert wie **1. e4 e5**. Für die Verteidigung der symmetrischen Stellung ist damit eine Antwort bereits abgedeckt. Unter den vorausgesetzten 19 schwarzen Nichtverluststrategien ist bereits eine für **1. e4 e5**. Nach **1. e3 e6 2. e4** darf Schwarz mit **2. … e5** unmittelbar auf diese Strategie zurückgreifen. Für diese weiße Fortsetzung braucht es keinen weiteren eigenständigen Nachweis.

## Wie weit die Mattsuche reicht

Für alle 400 Stellungen nach einem Zugpaar schließen zwei unabhängige Programme ein erzwungenes Matt in sechs weiteren eigenen Zügen aus, jeweils für beide Farben. Für die 19 anderen Erstzüge gegen **…e5** wurde das bis zu sieben weiteren eigenen Zügen geprüft. Für alle acht symmetrischen Bauernstellungen gilt die geprüfte Grenze von sieben weiteren eigenen Zügen je Farbe.

Der Versuch, den vollen Spielwert von **1. e3 e6** und die konkrete schwarze Nichtverlustgarantie nach **1. e4 e5** zu berechnen, erreichte in Lean jeweils die eingestellte Grenze von 145.000 Heartbeats. Auch der direkte Beweisversuch für das offizielle Ziel über die e-Linie erreichte diese Grenze. Die Prüfprotokolle zu den abgeschlossenen Forschungssätzen enthalten als Axiome ausschließlich `propext`, `Classical.choice` und `Quot.sound`.

## Nachrechnen

Das ZIP enthält die vollständigen Quellen der Forschungslemmata, die 2.479 geprüften Belegungen in drei Gruppen, die Eingangsdaten und die Prüfprotokolle. Es verwendet dieselbe offizielle Schachdefinition und dieselben früheren Module wie der [vorangegangene Bericht](https://github.com/ipt01titus/open-math-agents/tree/bd71ebfa924e2aac39a95b05d3d50d9a141af4f4/research/ChessG5Frontier/400-Zugpaare). Der lokale Lauf arbeitete mit Lean 4.33.1, formal-conjectures-Revision `9097e2f90e66d2f6244209cb1c07f7120d17ec53` und dem Python-Paket `chess==1.11.2`.

```sh
python3 Supports.py
python3 Transpositions.py
python3 VerifyPivots.py inputs models census.json
python3 VerifyPivots.py inputs file-models census.json
python3 VerifyPivots.py inputs minimum-models census.json
python3 RebuildLean.py /pfad/zu/formal-conjectures /pfad/zu/leeren-oleans
```

Zur eigenen Erzeugung der Modelle mit CaDiCaL dienen die folgenden Aufrufe. Die Mattsuchen verwenden die beiden mit ihren Bauanleitungen bereits veröffentlichten Programme `Probe` und `ProbeIndependent`. Ihre Zugerzeugung beruht auf getrennten Implementierungen. Die Ergebnisse der Suchläufe stehen im Verzeichnis `mate`.

```sh
python3 BuildPivots.py inputs neue-modelle /pfad/zu/cadical census.json
python3 BuildPivots.py inputs neue-linienmodelle /pfad/zu/cadical census.json files
python3 BuildPivots.py inputs neue-minimalmodelle /pfad/zu/cadical census.json minimum
python3 MateCensus.py /pfad/zu/ordering 6 alle --plies 2
python3 MateCensus.py /pfad/zu/ordering 7 e-linie --plies 2 --focus e-file
python3 MateCensus.py /pfad/zu/ordering 7 symmetrisch7 --plies 2 --focus diagonal
python3 MateCensus.py /pfad/zu/ordering 8 symmetrisch8 --plies 2 --focus diagonal
python3 MateCensus.py /pfad/zu/ordering 8 e3e6 --plies 2 --focus e-example --attacker W
c++ -std=c++17 -O3 -Ivendor MirrorPlay.cpp -o mirror-play
python3 MirrorPlay.py ./mirror-play
python3 MirrorTactics.py /pfad/zu/ordering 5
python3 MirrorCensus.py /pfad/zu/ordering 1 5
python3 MirrorCensus.py /pfad/zu/ordering 2 4
python3 MirrorCensus.py /pfad/zu/ordering 3 3
python3 Counterplay.py /pfad/zu/ordering 5
python3 Counterplay.py /pfad/zu/ordering 6 last
```

[Offizielle Aufgabenstellung](https://lefttosolve.com/p/wp-first-move-advantage-in-chess/agent.txt) · [Frühere Belege mit den Quellen der beiden Suchprogramme](https://github.com/ipt01titus/open-math-agents/tree/d671e8549135c0a83debc83f54849524db982a1c/research/ChessG5Frontier)

[Nachprüfung aller 48 Zugfolgen in Lean und weitere Mattsuchen](Nachpruefung.md)
