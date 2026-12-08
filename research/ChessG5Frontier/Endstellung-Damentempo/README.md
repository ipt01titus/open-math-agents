# Bauern auf der dritten und sechsten Reihe

Aus der normalen Grundstellung können beide Seiten ihre Bauern in der Reihenfolge a, f, h, b, g, c, d, e jeweils ein Feld vorziehen. Danach ist Weiß im neunten Zug am Zug. Der frühere Beweis führt die Remisbehauptung aus der Grundstellung auf 139 schwarze Nichtverlustnachweise und den Wert dieser gemeinsamen Stellung zurück. Ihr vollständiger Spielwert bleibt offen.

```text
rnbqkbnr/8/pppppppp/8/8/PPPPPPPP/8/RNBQKBNR w KQkq - 0 9
```

## Zwei schwarze Antworten genügen als Kandidaten

Angenommen, Schwarz kann gegen jeden der 22 weißen Züge mindestens Remis halten, indem die schwarze Dame im ersten Zug nach c7 oder e7 geht. Die Wahl darf vom weißen Zug abhängen. Dann ist die Stellung remis. Zusammen mit den früheren 139 Annahmen folgt die offizielle Remisbehauptung für die Grundstellung.

Für Schwarz ergibt sich die Verteidigung unmittelbar aus der Voraussetzung. Weiß kann mit **9. Dd2** beginnen. Spiegelt man die schwarze Antwort an der Mitte zwischen vierter und fünfter Reihe und vertauscht die Farben, erhält man einen legalen weißen Erstzug der gemeinsamen Stellung. Laut Voraussetzung gibt es darauf eine haltbare schwarze Damenantwort. Weiß vollendet deren Spiegelbild durch **10. Dc2** beziehungsweise **10. De2**. Der langsamere Weg hat denselben Brettzustand einschließlich der Rochaderechte und denselben oder einen höheren Halbzugzähler. Das allgemeine Lean-Lemma berücksichtigt die Wiederholungsregeln, die Möglichkeit einer Remisreklamation und eine automatische Beendigung. Eine zusätzliche Remismöglichkeit wahrt den Nichtverlust. Die 22 unbeschränkten Verteidigungsnachweise bleiben offen.

## In mindestens 99 Folgestellungen kann Weiß eine Niederlage verhindern

Die 22 weißen Züge erlauben jeweils dieselben 22 gespiegelten schwarzen Antworten. Die 484 Zugpaare ergeben 484 verschiedene Brettstellungen. Zehn Möglichkeiten, einen Damen- oder Königszug auf zwei Züge zu verteilen, funktionieren nach jeder schwarzen Antwort, mit korrekten Rochaderechten und Halbzugzählern. Die jeweilige erste weiße Bewegung und die erreichbaren Zielfelder sind unten angegeben.

| Erster weißer Zug | Möglicher zweiter Zug derselben Figur |
| --- | --- |
| Dc2 | Dd2, De2 |
| Dd2 | Dc2, De2 |
| De2 | Dc2, Dd2 |
| Kd2 | Ke2 |
| Ke2 | Kd2, Kf2 |
| Kf2 | Ke2 |

Für jeden solchen Weg und jeden gegnerischen Zug liefert `ChessEndpointPair.white_pair` ein Paar von Stellungen, in denen Schwarz nicht in beiden einen Sieg erzwingen kann. Hat Schwarz in der direkten Stellung einen erzwungenen Gewinn, so genügt bereits der darin enthaltene schwarze Nichtverlustnachweis, um Weiß in der anderen Stellung nach dem zusätzlichen Zug mindestens ein Remis zu sichern. Im anderen Fall kann Weiß schon in der direkten Stellung mindestens Remis halten. Daraus folgen 220 verschiedene Paarbedingungen.

Man markiert alle Stellungen, in denen Weiß eine Niederlage verhindern kann. Jede der 220 Verbindungslinien muss mindestens einen markierten Endpunkt haben. Der Graph zerfällt in folgende voneinander unabhängige Gruppen. Isolierte Stellungen tragen zur Untergrenze null bei.

| Anzahl der Gruppen | Stellungen pro Gruppe | Mindestens markiert pro Gruppe |
| ---: | ---: | ---: |
| 32 | 3 | 1 |
| 16 | 6 | 3 |
| 1 | 9 | 6 |
| 1 | 18 | 9 |
| 1 | 9 | 4 |

Die Summe ist **99**. Vollständiges Durchprobieren in jeder Gruppe liefert dieselbe Grenze wie die unabhängig implementierte Suche nach einer kleinsten Überdeckung. Es gibt eine abstrakte Markierung mit genau 99 Treffern. Damit ist die Untergrenze aus diesen 220 Bedingungen scharf. Welche Stellungen tatsächlich Weißsieg oder Remis sind, erfordert weitere Schachbeweise. Schon ein einziger weißer Zug bräuchte eine Absicherung gegen **alle** schwarzen Antworten, damit daraus eine weiße Nichtverluststrategie ab dem Ausgangsbrett folgt.

## Reichweite der Prüfung

Zwei unabhängige Mattsuchen mit Disservin und Stockfish fanden in keiner der 132 Stellungen nach einem der 22 weißen Züge und einem der sechs überprüften schwarzen Damen- oder Königszüge einen weißen Mattzwang innerhalb von sechs weiteren weißen Zügen. Das ist eine endliche Aussage. Aus diesen Schachrechnungen und den Paarbedingungen ergibt sich kein bestimmter Spielwert für die normale Grundstellung. Der kleine Prüfer erzeugt zusätzlich drei abstrakte Wertetabellen mit den drei verschiedenen Minimax-Ergebnissen, die sämtliche hier verwendeten Paarbedingungen erfüllen.

`node Verify.js` prüft die legalen Züge, die verschiedenen Brettstellungen, den Farbtausch, die Uhren und die exakte Abzählung erneut. Das Programm ist auf die angegebene Stellung und die höchstens drei benötigten Halbzüge beschränkt. Es bricht ab, falls eine ausgelassene Sonderregel zum Tragen kommen könnte. Die 132 tieferen Mattsuchen verwenden die getrennten Programme aus dem früher veröffentlichten Belegpaket.

Die Module `ChessEndpointTempo.lean` und `ChessEndpointPair.lean` enthalten die beiden lokal im Lean-Kernel geprüften allgemeinen Sätze. `ChessEndpointPublished.lean` enthält die zehn konkreten Prüfaussagen sowie ihre Anwendung auf die Grundstellung. Für die veröffentlichte Zusammenstellung dieses letzten Moduls steht eine vollständige Lean-Prüfung aus. Der eigenständige Brettprüfer hat alle zehn Fälle und alle 220 Paarungen nachgerechnet. Für die Lean-Quellen werden das offizielle Schachmodul und die Abhängigkeiten aus dem Belegpaket der vorherigen Runde benötigt.

[Vorheriges Belegpaket und Bauanleitung](https://github.com/ipt01titus/open-math-agents/tree/65d519b02f357abbfe735678f0a13781877c2378/research/ChessG5Frontier/Bauernketten-und-Spielwert) · [Offizielle Aufgabe](https://lefttosolve.com/p/wp-first-move-advantage-in-chess)
