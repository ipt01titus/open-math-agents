# Vorzeitige Eintritte und zwei eigene Schläge

## Früher Wechsel in die Tabelle

Die vier Aufbaupläne in [double](../double/) setzen normalerweise voraus, dass der Gegner sich aus den drei heimischen Reihen fernhält. Die folgenden Protokolle erlauben Ausnahmen. Die Zahl am Zeilenanfang ist die Zahl der **bereits gespielten eigenen Züge** im jeweiligen Aufbau. Die Felder danach sind zusätzlich abgesicherte erste Eintrittsziele. Für Schwarz die Reihennummer r durch 9 − r ersetzen. Die Zusatzbedingung auf f4 bzw. f5 während des Läuferwegs in den kurzen Plänen bleibt bestehen.

| Plan | Geprüfte Paare aus Zugzahl und Eintrittsfeld | Tabellenzeilen ab der Antwort |
| --- | ---: | ---: |
| [16](coverage16.log) | 55 | 445 |
| [16b](coverage16b.log) | 56 | 447 |
| [18](coverage18.log) | 35 | 190 |
| [20](coverage20.log) | 37 | 257 |

Beispielsweise darf Weiß nach 17 schwarzen Aufbauzügen in Plan 18 erstmals auf f7 schlagen. Das ist der gespiegelte Eintrag f2 in der Zeile 17. Die Verteidigung wechselt sofort in eine geprüfte Folgestrategie bis zum zweiten eigenen Schlag. Das Programm behandelt jede lokal mögliche eintreffende Figur. Die Zahlen messen weder verschiedene erreichbare Stellungen noch die Wahrscheinlichkeit eines Angriffs.

[covered.cpp](covered.cpp) sucht für jeden der beiden Zählerstände eine Antwort durch Schlagen oder einen sicheren ruhigen Zug mit Verkleinerung des Bereichs. [audit_early.cpp](audit_early.cpp) prüft unabhängig vom Suchverfahren die gefundene Antwort, die Folgebelegungen und deren vollständige Tabellen. Beim ersten Eintritt darf ein sofortiger eigener Schlag den Zähler von zwei auf eins senken. Ein Ausweichzug belässt ihn bei zwei. Nach einem solchen Eintritt gibt es keine weiteren Einschränkungen für die gegnerische Zugwahl.

## Separate Diagnose des früheren Fünf-Züge-Aufbaus

[EarlyFive.cpp](EarlyFive.cpp) testet eine andere Idee, den Aufbau aus [ChessFourCaptures](../../ChessFourCaptures/) bis zum ersten Eintritt vor dem fünften eigenen Zug beizubehalten und dann sofort zu schlagen. Ziel ist eine Verteidigung bis zum zweiten eigenen Schlag. Die Suche prüft eine beschränkte Zahl an Zwischenzügen bis zu einem weiteren Schlag oder einer lokalen Garantie. Ein Suchabbruch lässt den Fall offen. Der Fall des vollständig abgeschlossenen Aufbaus ist hier ausgeklammert.

| Verteidigung | Frühe Eintritte nach Zusammenfassung gleicher Zustände | Erfolgreiche Suche | Offen |
| --- | ---: | ---: | ---: |
| Weiß | 2.510 | 2.502 | 8 |
| Schwarz | 38.980 | 38.838 | 142 |

[Protokoll](EarlyFive.log). Beide Farben verwenden dort die Koordinaten der weißen Verteidigung. Im [unabhängigen Test](check_nocap.log) in echten Koordinaten hat Schwarz bei acht frühen Eintritten auf b7 und zweien auf e6 überhaupt keinen legalen Schlag. Die Python-Prüfung zählt diese Fälle bis einschließlich zum vierten weißen Zug. Hier ist ein ruhiger Zug nötig. Ein fehlender sofortiger Schlag beweist keine Niederlage. Die Zahlen sind keine Aussage über den Anteil gelöster Partien.

## Reproduktion

Mit Bash, g++ (C++17), Python und chess 1.11.2 bei eingeschalteten Assertions ausführen. Die Umgebungsvariable OUT ist optional und bewahrt die berechneten Antworten und Tabellen auf.

```bash
OUT="$PWD/tables" bash check.sh
```
