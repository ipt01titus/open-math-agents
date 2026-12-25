# R2.H2 · Der sechste weiße Zug in die schwarze Hälfte

**Aus der Grundstellung kann Schwarz ein Matt bis einschließlich der sechsten weißen Landung verhindern, sofern höchstens eine dieser Landungen schlägt.** Dabei ist eine Landung jeder weiße Zug mit Ziel auf den Reihen 5 bis 8. Auch ein Zug von h5 nach b5 zählt. Zwischen den Landungen sind beliebig viele regelkonforme Züge zugelassen. Wenn die sechste Landung ausbleibt und die Bedingung eingehalten wird, gilt der Schutz bis zum Ende der Partie.

Der computergestützte Nachweis reicht in mehreren Fällen weiter. **Der Satz ohne jede Schlagbedingung bleibt für sechs Landungen offen.** Für [fünf Landungen](../ChessBlackSeven) liegt er bereits vor. Die beiden Beweise dürfen verschiedene schwarze Antworten wählen. Auch [R2.H2](https://lefttosolve.com/p/wp-first-move-advantage-in-chess.R2.H2) selbst bleibt offen.

## Welche Schläge sind zugelassen?

Die gemeinsame Verteidigung beginnt, solange Weiß noch nicht gelandet ist, mit **…Sc6, …d6, …Le6, …Sf6, …Dd7**. Danach pendelt der schwarze Turm zwischen a8 und c8. Die erste Landung unterbricht diesen Ablauf sofort. Schwarz kennt jetzt Zugnummer, Figur, Ziel und Turmstellung. Damit kann Schwarz die stärkste passende Zeile der Tabelle auswählen, ohne einen künftigen weißen Zug zu kennen.

| Erste Landung | Welche Landungen dürfen zusammen höchstens einmal schlagen? |
| --- | --- |
| Allgemein | 2 bis 6. Ein Schlag bei der ersten Landung auf e6 oder f7 zählt ebenfalls. |
| Im zweiten weißen Zug mit einer anderen Figur als der Dame | 2 bis 5 |
| Im vierten weißen Zug ohne Schlag, außer auf b6, g6, c5, e5 und h5 | 2 bis 5 |
| Im vierten weißen Zug als Schlag auf a7, e7, g7, h7 oder d6 | 2 bis 5 |
| Im fünften weißen Zug als Schlag auf e6 | 1 bis 5 |
| Im fünften weißen Zug in allen anderen Fällen | 2 bis 5 |
| Ab dem sechsten weißen Zug, beliebige Figur | 2 bis 5 |
| Ab dem sechsten weißen Zug mit der Dame in einem der [33 geprüften Fälle](logs/queen.log) | Keine Einschränkung |

In allen Zeilen mit „2 bis 5“ dürfen die erste und die sechste Landung zusätzlich schlagen. Alle Aussagen beziehen sich auch auf kürzere Verläufe, solange die Grenze eingehalten wird. Wird sie überschritten, schützt der betreffende Nachweis bis unmittelbar vor dem überschreitenden Zug.

Nach dem Aufbau gibt es für die Dame je Turmstellung 20 geometrisch mögliche erste Zielfelder. Der Nachweis ohne Schlaggrenze fehlt bei Ta8 für **b5, b7, c6, g5** und bei Tc8 für **b5, b7, g5**. Die 33 Fälle sind Kombinationen von Turmstellung und Zielfeld. Ihre Zahl sagt nichts über die Häufigkeit in Partien oder den Anteil gelöster Varianten des Gesamtproblems aus.

## Warum Schwarz nach der ersten Landung reagieren muss

In der [Beispielpartie](search/sixth.pgn) kommen die weißen Landungen in den Zügen 8, 9, 10, 12, 13 und 14. Nach 8.Dh5 kann der Springer auf f6 die Dame schlagen. Setzt Schwarz das Turmpendel fort und versäumt auch spätere Abwehrmöglichkeiten, ist folgendes Matt möglich.

**8.Dh5 Tc8 9.Db5 Ta8 10.Db6 Tc8 11.Tb3 Ta8 12.Dxb7 Tb8 13.Dxb8+ Sxb8 14.Txb8#**

Der Läufer auf a4 fesselt die schwarze Dame auf d7 an den König auf e8. Die Dame kann sich deshalb auf c8 nicht zwischen Turm und König stellen. [Lean](lean/ExampleSix.lean) prüft die legale Partie ab der Grundstellung, das Ausbleiben früherer Partieenden und Remisreklamationen, die sechs Landungen und das Matt. Es prüft außerdem, dass **8…Sxh5** legal ist und kein Matt vorliegt. Die externe Suche sichert nach diesem Schlag alle fünf weiteren Landungen ab. Das Beispiel widerlegt also nur die gezeigte Fortsetzung.

## Eine zweite Verteidigung gegen Umwandlungen

[advanced.cpp](search/advanced.cpp) prüft eine eigenständige Strategie ohne Schlagbedingung. Sie schützt immer durch die vierte Landung und verhindert bis dahin, dass ein weißer Bauer die siebte Reihe erreicht. Steht unmittelbar nach der vierten Landung ein weißer Bauer auf Reihe 6, reicht der Schutz durch die fünfte. Steht unmittelbar nach der fünften einer auf Reihe 7, reicht er durch die sechste, auch gegen alle vier Umwandlungsarten.

Damit ist jede weiße Umwandlung vor der sechsten Landung ausgeschlossen und ein Matt durch eine Umwandlung auf der sechsten abgewehrt. Fehlt bei der vierten oder fünften Landung der jeweils nötige Bauer, reichen die restlichen Landungen für keine Umwandlung mehr. Diese Strategie darf nicht rückwirkend anhand späterer Bauernzüge mit der ersten kombiniert werden.

## Was Lean beweist und was fehlt

[Cut.lean](lean/Cut.lean) formuliert die allgemeine Zeile der Tabelle als Verteidigung mit einem verfügbaren Schlag. `BlackSixth.exact_six` beweist für die offiziellen Spielverläufe

```lean
Landings 6 ↔ ∃ S, Policy bill S ∧ Escapes S
```

Man braucht **dieselbe** Verteidigungstabelle S für beide Bedingungen. Die erste Bedingung sichert die Verteidigung bis zur Schlaggrenze. Die zweite verlangt ab jedem erlaubten weißen Zug, der diese Grenze erstmals überschreitet, eine Verteidigung für die verbleibenden **null bis vier** Landungen. Die Stellung unmittelbar nach dem Schlag muss dabei immer auf Matt geprüft werden, auch wenn keine Landung übrig ist. Genau diese Fortsetzungen sind allgemein offen. Die externe Suche liefert die erste Bedingung als Schachargument. Ein Lean-Zertifikat der Suchprogramme fehlt.

[LandingLedger.lean](lean/LandingLedger.lean) verfolgt weiße Bauernzüge, Umwandlungen und Verluste nach Figurentyp, bei Läufern auch nach Feldfarbe. Jede weiße Umwandlung verbraucht mindestens vier Bauernlandungen. Waren die ersten beiden Landungen keine Bauernzüge, gilt die [Fluchtregel über d7 und f7](../ChessBlackSeven) unter ihren lokalen Voraussetzungen und der Bedingung `QueenAccounted` noch für die sechste Landung.

War nur die erste Landung kein Bauernzug, müsste für ein Matt trotz beider lokaler Fluchtkandidaten und `QueenAccounted` schon vorher eine Umwandlung stattgefunden haben. Dazu müssten alle vier folgenden Landungen Bauernzüge gewesen sein. Vor dem Mattzug müssten zwei weiße Damen oder zwei weißfeldrige Läufer vorhanden sein. Nach dem Zug müsste mindestens eine Dame auf den Reihen 1 bis 4 stehen oder beide weißfeldrigen Läufer dort stehen. Das sind notwendige Bedingungen unter den genannten Voraussetzungen. Die Verteidigung muss die Voraussetzungen in jeder benutzten Stellung erst herstellen.

## Nachprüfen

Die [Beschreibung der Suche](SEARCH.md) erläutert die Fallaufteilung, das Zählen der Schläge und den Umgang mit unbekannten Feldern. Aus diesem Verzeichnis in einem Checkout des gesamten Forschungszweigs ausführen.

```bash
sha256sum -c SHA256SUMS
bash replay.sh
bash verify.sh
```

Für die Schachprüfung werden g++ mit C++17 und Python mit python-chess benötigt. `bash replay.sh --quick` lässt nur die C++-Suche über die Damenfälle aus. Python überprüft dann weiter die gespeicherte Liste, die Eröffnungszahlen und die Beispielpartie. Die vollständige Suche lässt sich auch gruppenweise wie in [replay.sh](replay.sh) ausführen.

Für Lean 4.33.1 und Mathlib siehe [Einrichtung](../ChessReset118/README.md). `verify.sh` baut die Abhängigkeiten mit angepassten Importen, `--full` mit der unveränderten Aufgabendatei. Für den hier protokollierten Lauf wurden die vorhandenen Abhängigkeiten bis `FifthSplit` über `LEAN_PATH` verwendet und mit `--built` die beiden Läuferdateien und alle drei neuen Module neu gebaut. Die 22 neuen Axiomprüfungen in [Cut](logs/Cut.log), [LandingLedger](logs/LandingLedger.log) und [ExampleSix](logs/ExampleSix.log) verwenden nur die üblichen Lean-Axiome. Die Auswertung der C++-Suche ist davon getrennt.
