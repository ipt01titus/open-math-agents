# R2.H2 · Sechs Landungen mit zwei beliebigen Schlaglandungen

**Aus der Grundstellung kann Schwarz ein Matt bis einschließlich der sechsten weißen Landung verhindern, sofern höchstens zwei dieser Landungen Schläge sind.** Die beiden Schläge dürfen auf beliebigen Feldern stattfinden, auch nacheinander und auch als fünfte und sechste Landung. Dies ist ein computergestützter Teilbeweis. Die allgemeine Aussage für sechs Landungen und [R2.H2](https://lefttosolve.com/p/wp-first-move-advantage-in-chess.R2.H2) bleiben offen.

Eine Landung ist jeder weiße Zug mit Ziel auf den Reihen 5 bis 8. Dh5–b5 zählt ebenso wie Dd1–h5. Andere weiße Züge und alle schwarzen Züge verbrauchen keine Landung. Die Anzahl der Zwischenzüge ist nur durch die Spielregeln begrenzt. Ohne sechste Landung gilt der Schutz bis zum Partieende, sofern die Schlagbedingung eingehalten wird. Überschreitet Weiß die Grenze, reicht die Aussage bis unmittelbar vor den überschreitenden Zug.

[Früher](../ChessBlackEight) war aus der Grundstellung ein beliebiger Schlag unter sechs Landungen gesichert. Für [fünf Landungen](../ChessBlackSeven) gilt bereits eine Verteidigung ohne Schlagbedingung. Die schwarzen Antworten der verschiedenen Beweise können voneinander abweichen.

## Wie die Fälle zusammenpassen

Solange Weiß noch keine Landung gemacht hat, spielt Schwarz **…Sc6, …d6, …Le6, …Sf6, …Dd7** und anschließend Ta8–c8–a8 im Wechsel. Auf die erste Landung reagiert Schwarz sofort entsprechend der bisherigen Zugfolge. Die Wahl der Teilstrategie braucht keine Kenntnis künftiger weißer Züge.

| Erste Landung im weißen Zug | Abdeckung für zwei beliebige Schläge |
| --- | ---: |
| 1 | unmöglich |
| 2 | 24 von 24 Zugfolgen |
| 3 | 1.006 von 1.006 Zugfolgen |
| 4 | 32.221 von 32.221 Zugfolgen |
| 5 | 950.672 von 950.672 Zugfolgen |
| ab 6 mit Ta8 | 84 von 84 geometrisch möglichen Paaren aus Figur und Ziel |
| ab 6 mit Tc8 | 84 von 84 geometrisch möglichen Paaren aus Figur und Ziel |

Die **983.923** konkreten Zugfolgen enden bei der ersten Landung und folgen bis dahin dem genannten schwarzen Aufbau. Die beiden Turmstellungen decken auch beliebig späte Erstlandungen ab. Diese Zahlen sind kein Maß für den Anteil gelöster Schachpartien. Wie nach der ersten Landung alle weiteren zugelassenen Züge behandelt werden, erläutert der [Beweisgang](SEARCH.md).

Ein schwieriger Fall tritt schon nach **1.e4 Sc6 2.Dh5 d6 3.e5** auf. Auch **1.e4 Sc6 2.e5 d6 3.Dh5** führt zur gleichen Stellung. Auf beide Zugfolgen genügt **3…Le6**. [centre.cpp](search/centre.cpp) prüft beide Reihenfolgen mit vier verbleibenden Landungen und zwei noch verfügbaren Schlägen. Die [Sonderfälle auf f7](logs/recapture.log) schließen unter anderem **3.Lxf7+ Kxf7** und **3.Dxf7+ Kxf7** ein.

## Wann sind drei Schläge gesichert?

Unter demselben Aufbau darf **die erste Landung zusätzlich schlagen**, wenn sie eine dieser Bedingungen erfüllt.

| Zeitpunkt der ersten Landung | Zielfelder mit zwei weiteren erlaubten Schlägen |
| --- | --- |
| im fünften weißen Zug | a7, d6, h7 |
| ab dem sechsten weißen Zug | a7, c6, d6, g7, h7 |

Im fünften Zug sind das [29.981 konkrete Zugfolgen](logs/count.log), davon 6.998 auf a7, 13.033 auf d6 und 9.950 auf h7. Später erfasst die [Zusatzprüfung](logs/three.log) je Turmstellung 16 Paare aus Figur und Ziel. Diese Wahl kann Schwarz schon bei der ersten Landung treffen. Die anderen beiden Schläge dürfen dann beliebig unter den fünf weiteren Landungen liegen.

## Eine zweite Verteidigung

Eine gesonderte Prüfung sichert sechs Landungen, solange die weißen Schlaglandungen zusammen **höchstens zwei Punkte** kosten.

| Ziel eines weißen Schlags | Kosten |
| --- | ---: |
| a5 bis a8 | 0 |
| b5 bis h5 oder b6 bis h6 | 1 |
| b7 bis h7 oder b8 bis h8 | 2 |

Ruhige Landungen kosten null Punkte und verbrauchen eine Landung. Damit sind beispielsweise zwei Schläge auf Reihe 6 und zusätzlich Schläge auf der a-Linie möglich. Die Hauptaussage oben erfasst dafür auch zwei Schläge auf Reihe 7. Aus beiden Resultaten folgt keine gemeinsame Verteidigung, die erst nachträglich die günstigere Regel auswählt.

## Was Lean beweist

[TwoStrikes.lean](lean/TwoStrikes.lean) verwendet die Spielhistorien und Regeln der ursprünglichen Aussage. Die [Axiomenprüfung](logs/TwoStrikes.log) zeigt für sechs geprüfte Sätze nur Standardaxiome.

* `restrict_weight`, `bookkeeping`, `lift_weight` und `combines` behandeln den Übergang von den Punktkosten zur Anzahl der Schläge. Dazu wird festgehalten, ob ein erster Schlag die Reihe 7 oder 8 erreicht hat.
* `exact_two` charakterisiert die Verteidigung gegen zwei Schläge durch eine gemeinsame Tabelle mit Punktkosten ohne Ausnahme für die a-Linie und durch die nötigen Fortsetzungen beim zweiten Schlag. Ist einer der beiden Schläge auf Reihe 7 oder 8 gelandet, bleiben danach höchstens vier Landungen ohne weiteren Schlag zu prüfen.
* **`exact_six`** charakterisiert den Satz ohne Schlagbedingung. Es muss eine Verteidigung für zwei beliebige Schläge geben, die **bei jedem möglichen dritten Schlag** sofort Matt ausschließt und je nach Stand noch null bis drei weitere Landungen ohne Schlaggrenze absichert. Der Anschluss muss für dieselbe bisherige Verteidigung gelten. Selbst bei null verbleibenden Landungen ist der Matttest nötig.

Die C++-Suche liefert die Schachargumente für die beiden bedingten Aussagen. Die Übereinstimmung des Suchprogramms mit den Lean-Regeln ist nicht formal bewiesen. Insbesondere gibt es hier keinen Lean-Beweis von `Two`, `Landings 6` oder `H2`. Die Lücke am dritten Schlag ist eine offene Beweispflicht. Sie belegt keinen erzwungenen weißen Gewinn.

## Nachprüfen

Die Verzeichnisse unter `research` müssen nebeneinander liegen. Die folgenden Befehle laufen in `research/ChessBlackNine`.

```bash
sha256sum -c SHA256SUMS
bash replay.sh --quick
bash replay.sh --tactics
bash replay.sh
bash verify.sh
```

* `--quick` vergleicht die unabhängigen Python-Zählungen und die Vereinigung der frühen Fälle mit den Protokollen. `--tactics` übersetzt und wiederholt zusätzlich die Sonderprüfungen für Rückschläge, e5 mit Dh5 und 3.Lxc6+. Ohne Option laufen alle C++-Suchen einzeln. Der vollständige Lauf benötigt erheblich mehr Zeit. Verwendet wurden g++ 14.2.0 mit C++17, Python 3.12 und das Paket `chess==1.11.2`. Die Protokolle stammen aus den jeweiligen Einzelläufen.
* Für Lean 4.33.1 wird Mathlib auf `LEAN_PATH` benötigt. `verify.sh` prüft die Quelldateien und baut die benötigten Module. Beide Aufrufe wurden erfolgreich getestet. Die Option `--built` setzt bereits geprüfte Importe bis einschließlich `BlackH2` und `Thirty` voraus. Beim vollständigen Lauf erscheint eine Warnung zum offenen Hauptsatz in der unveränderten Aufgabenstellung. Keiner der sechs geprüften Sätze verwendet diesen Platzhalter. Aus `Initial` werden nur die unveränderten Deklarationen `Region` und `original` gebraucht. Das Skript extrahiert sie ohne den separaten Beweis für vier Züge. Danach werden `Landings`, `FifthSplit`, `Cut` und `TwoStrikes` neu übersetzt.
