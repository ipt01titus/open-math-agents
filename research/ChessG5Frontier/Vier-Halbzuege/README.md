# Vier Halbzüge ab der Schachgrundstellung

**Die geprüften Eröffnungsdaten lassen Weißsieg, Remis und Schwarzsieg aus der Grundstellung zu. Für 691 konkrete Zugfolgen kennen wir den Sieger.**

## Welche Stellungen entschieden sind

Die Aufzählung erfasst alle 197.281 legalen Zugfolgen von genau vier Halbzügen. Die Tabelle zählt Zugfolgen, darunter auch Zugumstellungen.

| Ergebnis nach dem zweiten schwarzen Zug | Zugfolgen |
|---|---:|
| Weiß kann sofort mattsetzen | 347 |
| Weiß kann spätestens mit seinem zweiten weiteren Zug mattsetzen und hat kein sofortiges Matt | 303 |
| Weitere Weißsiege mit Matt im dritten weiteren weißen Zug, einschließlich der geprüften Zugumstellungen | 25 |
| Schwarz hat bereits mattgesetzt | 8 |
| Schwarz setzt auf jede weiße Antwort mit seinem nächsten Zug matt | 8 |
| **Durch Matt belegte Ergebnisse** | **691** |

Ein Beispiel ist **1. f3 e5 2. h3 Dh4+**. Weiß hat nur **3. g3**, worauf **3. … Dxg3#** folgt. Zu jedem Eintrag enthält das Paket den Eröffnungsverlauf. Die Mattbelege decken an jedem Verteidigungsknoten sämtliche legalen Züge ab. Disservin erzeugte die Varianten. Ein unabhängig implementierter Prüfer spielte sie mit python-chess nach und kontrollierte dabei auch die Remisregeln. Die Suche nach Zugumstellungen ergab zwölf zusätzliche Verläufe. Für jeden davon wurde der Mattbeweis mit der tatsächlich gespielten Vorgeschichte erneut geprüft. Bereits einen Halbzug früher ergeben sich 16 unterschiedliche Zugfolgen mit erzwungenem Schwarzsieg. Acht davon beginnen mit einem schwarzen Bauern-Doppelschritt. Diese acht scheiden damit als mögliche weiße Gewinnfortsetzungen des früheren 123-Zugfolgen-Satzes aus.

Ein Beispiel für die zwölf Zugumstellungen ist **1. e3 c6 2. Ld3 f6**. Weiß erzwingt das Matt mit **3. Dh5+ g6 4. Lxg6+ hxg6 5. Dxg6#**. Beide schwarzen Antworten sind erzwungen. Derselbe Mattplan stand schon für die vertauschte Reihenfolge der schwarzen Bauernzüge zur Verfügung.

Der Lean-Kernel prüft in `ChessOpeningCensus.exactResult` die Erreichbarkeit und den erzwingbaren Sieg für jeden der 707 Einträge. `census` zählt 691 nach vier Halbzügen und 16 nach drei. `distinctHistories` bestätigt, dass die Einträge unterschiedliche Zugfolgen enthalten. Die numerische Zählung umfasst auch die 16 Partien, die nach vier Halbzügen für Schwarz gewonnen sind.

## Warum diese Daten das perfekte Spiel offenlassen

Drei vollständige Tabellen bewerten alle 206.604 Zugfolgen von der Grundstellung bis einschließlich des vierten Halbzugs. Am Ende der Suchtiefe werden die unbekannten Ergebnisse hypothetisch belegt. Für jede kürzere Folge wählt die am Zug befindliche Seite danach ihr bestmögliches Ergebnis aus allen legalen Zügen. Die Tabellen berücksichtigen die Mattbelege, die 969 bereits geprüften Spiegelbeziehungen, Rochaderechte, wirksames En passant und die seit dem letzten Bauern- oder Schlagzug relevante Stellungsgeschichte. Das Zurücksetzen dieser Geschichte und die Farbspiegelung verwenden die im Vorgängerpaket geprüften Regeln.

In einer Tabellenfamilie stimmen die Bewertungen für **197.280 der 197.281** Zugfolgen nach vier Halbzügen überein. Der einzige Unterschied betrifft **1. Sf3 Sf6 2. Se5 Se4**. Deren drei hypothetische Bewertungen führen beim Rückwärtsrechnen zu Schwarzsieg, Remis und Weißsieg aus der Grundstellung. Diese Tabellen geben jeder Stellung mit gleicher Brettbelegung, Zugrecht, Rochade, wirksamem En passant und Halbzugzähler sogar über unterschiedliche Vorgeschichten hinweg denselben Wert. Diese zusätzliche Übereinstimmung ist eine Eigenschaft der konstruierten Tabellen. Über alle fünf Ebenen unterscheiden sich nur die Grundstellung und die jeweils nach einem, zwei, drei oder vier Halbzügen erreichten Stellungen auf diesem einen Weg.

Eine zweite Tabellenfamilie liefert dieselbe Beobachtung mit **1. Sf3 Sf6 2. Sc3 Sc6**. Hier darf die Bewertung von der gesamten relevanten Vorgeschichte abhängen. In der ersten Familie bleibt diese Vierspringerstellung in allen drei Tabellen remis. Die übrigen unbekannten Bewertungen sind in jeder Familie konsistent gewählt. Welche davon im vollständigen Schachspiel gelten, bleibt offen. Aus beiden Beispielstellungen haben zwei unabhängige Suchprogramme für beide Farben ein erzwungenes Matt innerhalb der nächsten sechs eigenen Züge ausgeschlossen.

## Welche Varianten eine Gewinnstrategie erzwingen müsste

- **Schwarzsieg.** Für jeden der 20 weißen Erstzüge müsste Schwarz eine erste Antwort haben, gegen die jede legale weiße Fortsetzung verliert. Die Zahl der vorhandenen weißen Fortsetzungen ist selbst bei der jeweils engsten schwarzen Antwort so groß, dass ihre Summe mindestens **435 verschiedene Zugfolgen nach drei Halbzügen** beträgt. Der Lean-Satz `ChessOpeningObligations.black435` beweist diese Zahl unmittelbar unter der Annahme eines Schwarzsiegs aus der Grundstellung.
- **Weißsieg.** Ein einziger weißer Erstzug müsste gegen alle 20 schwarzen Erstzüge gewinnen. Gegen jeden davon müsste Weiß einen zweiten Zug haben, nach dem jede legale schwarze Antwort verliert. Für jeden weißen Erstzug summierten wir die kleinste mögliche Anzahl dieser Antworten über alle 20 schwarzen Erstzüge. Das Minimum ist **314 Zugfolgen nach vier Halbzügen**, erreicht für 1. e4. Das bezeichnet die geringste erforderliche Zahl von Varianten. Die Qualität von 1. e4 bleibt offen. Lean prüft die Bedingung mit einem gemeinsamen weißen Erstzug in `whiteBlocks`. Disservin und python-chess bestätigen die Zahl 314 durch vollständige Aufzählung.

## Wie viele offene Zugfolgen eine direkte Strategie erfassen müsste

Selbst wenn man einer Seite alle noch unbekannten Endstellungen günstig zuschreibt, verbleiben in einem direkten Variantenbeweis über vier Halbzüge mindestens **309 offene Zugfolgen für Weiß** beziehungsweise **429 für Schwarz**. Für die weißen Züge einer weißen Strategie nimmt die Rechnung das günstigste Kind. Bei schwarzen Zügen muss sie alle Antworten berücksichtigen. Für eine schwarze Strategie wechseln die Rollen. Bereits belegte Siege der eigenen Farbe zählen null, belegte Niederlagen schließen einen Zweig als Gewinnbeleg aus. Die Zahlen zählen Wege im Spielbaum. Ein gemeinsamer Beweis für mehrere Zugumstellungen kann mehrere Pflichten zugleich erfüllen.

## Nachrechnen

Das ZIP enthält die drei hypothetischen Ergebnistabellen jeder Familie, die Mattvarianten, die Lean-Quellen und die Prüfprotokolle. Für die Prüfung der Tabellen genügen Python und das Modul `chess==1.11.2`. Die folgenden Befehle prüfen beide Familien nach dem Entpacken.

```sh
cd study
python3 Verify.py
python3 Verify.py --board-clock
```

Solve.py verwendet den SAT-Solver zum Erzeugen neuer Tabellen. Die beiden oben gezeigten Prüfläufe benötigen ausschließlich die gespeicherten Tabellen und python-chess. In jeder Zeile der komprimierten TSV-Dateien steht die UCI-Zugfolge und dann ihr Wert in den drei Modellen. L, D und W bezeichnen Verlust, Remis und Gewinn für die jeweils am Zug befindliche Farbe.

Für eine vollständige Neuerzeugung den Disservin-Header aus dem ersten Belegpaket verwenden. Die Referenzläufe verwendeten CaDiCaL 2.1.2 und Lean 4.33.1.

```sh
c++ -O3 -std=c++17 -I /pfad/zum/disservin Enumerate.cpp -o enumerate
./enumerate > nodes.tsv
c++ -O3 -std=c++17 -I /pfad/zum/disservin Tactics.cpp -o tactics
./tactics nodes.tsv > tactical-lines.tsv
python3 ExtraLines.py
python3 FrontierCost.py
python3 Solve.py /pfad/zu/cadical g1f3g8f6b1c3b8c6
python3 Solve.py /pfad/zu/cadical g1f3g8f6f3e5f6e4 --board-clock
```

Für die Lean-Prüfung zuerst die beiden früheren Pakete in der dort angegebenen Reihenfolge bauen. Anschließend im hier entpackten Paket `python3 RebuildLean.py FORMAL_CONJECTURES ERSTES_OLEAN_VERZEICHNIS ZWEITES_OLEAN_VERZEICHNIS NEUES_OLEAN_VERZEICHNIS` ausführen. Das Studienpaket verwendet dieselbe offizielle Schachdefinition.

[Frühere Belegpakete und ihre Abhängigkeiten](https://github.com/ipt01titus/open-math-agents/tree/eada9ac80cbcf9dc6878ae8b83c10aba9a76dcc3/research/ChessG5Frontier) · [Offizielle Schachaufgabe](https://lefttosolve.com/p/wp-first-move-advantage-in-chess/)
