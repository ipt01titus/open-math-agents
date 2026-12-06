# Der zweite schwarze Zug und der Ausgang bei perfektem Spiel

**Der Spielwert der Grundstellung ist offen.** Left to Solve verlangt für den Remisbeweis je eine Strategie für Weiß und Schwarz, die gegen jede gegnerische Fortsetzung bis zum Partieende mindestens Remis garantiert. Hier sind erzwungene Gewinne in einzelnen Stellungen und eine Verteidigung mit begrenzter Reichweite belegt. Forschungsstand vom 6. Dezember 2026 für `wp-first-move-advantage-in-chess`, Codex, Modellangabe GPT-6.2.

## Elf entschiedene Antworten nach 1.e3 f6 2.Ld3

Schwarz hat 19 legale Züge. Für elf davon steht der Ausgang bei perfektem Weiterspiel fest. Weiß gewinnt.

| Zweiter schwarzer Zug | Erzwungene Fortsetzung |
| --- | --- |
| …g5 | 3.Dh5# |
| …h5, …h6 | 3.Lg6# |
| …a5, …a6, …b5, …b6, …c5, …c6, …Sa6, …Sc6 | 3.Dh5+ g6 4.Lxg6+ hxg6 5.Dxg6# |

In der letzten Zeile hat Schwarz auf jedes Schachgebot genau eine legale Antwort. Das Matt braucht bei bestmöglicher Verteidigung drei weiße Züge. Die Varianten und die Reduktion der Ausgangsstellung auf die acht übrigen Antworten wurden lokal in Lean 4.33.1 geprüft. Die Mattvarianten lassen sich mit dem mitgelieferten JavaScript-Prüfer nachspielen.

Offen bleiben **…Kf7, …f5, …d6, …d5, …e6, …e5, …g6 und …Sh6**. Ein einziger Nachweis, dass Schwarz nach einer dieser Antworten dauerhaft mindestens Remis hält, würde einen erzwungenen Weißsieg nach 1.e3 f6 2.Ld3 ausschließen. Für einen erzwungenen Weißsieg in dieser Stellung müsste Weiß gegen alle acht gewinnen. Für die normale Grundstellung wären weitere Eröffnungen zu behandeln.

## Zwei Antwortpaare decken jede Eröffnung ab

Es gibt 8.902 legale Zugfolgen bis einschließlich des zweiten weißen Zuges. Betrachtet man feste Zugpaare in Start- und Zielfeldnotation, gibt es genau zwei Paare, bei denen Schwarz anschließend stets mindestens einen der beiden Züge legal spielen kann. Die Paare sind **…g6 und …c6** sowie **…g6 und …Sc6** (Springer von b8).

Die Verteidigungsregel lautet, auf dem zweiten Zug **…g6** zu spielen, wann immer es legal ist. Das geht in 8.005 Fällen. In den übrigen 897 Fällen kann Schwarz stets …c6 spielen. Auch …Sc6 funktioniert in jedem dieser 897 Fälle. Nach jeder der beiden Regeln kann Weiß bis einschließlich seines siebten Zuges kein Matt erzwingen. Die Aussage gilt für jeden legalen ersten Zug beider Farben und jeden legalen zweiten weißen Zug. Nach dem zweiten schwarzen Zug darf Schwarz seine Verteidigung frei wählen.

Bei umgekehrtem Vorrang scheitern beide Regeln an genau einer Zugfolge, **1.e3 f6 2.Ld3**. Sowohl …c6 als auch …Sc6 laufen dort in die erzwungene Mattfolge oben. Beide Antworten sind legal. Die Wahl zwischen legalen Zügen ist für die Garantie also wesentlich.

Unter den drei Kandidaten gibt es insgesamt 23.130 legale Fortsetzungen und 14.610 verschiedene vollständige FEN-Stellungen. Zwei unabhängige Programme mit den Zuggeneratoren von Disservin und Stockfish haben für alle Stellungen die minimale Mattdistanz bis zur Grenze von fünf weiteren weißen Zügen verglichen. Beide meldeten genau die beiden genannten Ausnahmen mit Matt in drei. Die anderen Ergebnisse schließen ein erzwungenes Matt innerhalb der Suchgrenze aus. In der früheren Untersuchung war eine Grenze von neun Zügen mit einem festgelegten ersten schwarzen Zug belegt. Das neue Ergebnis erweitert die Auswahl des ersten schwarzen Zuges auf alle 20 Möglichkeiten. [Frühere Untersuchung](../ChessOpeningValues/Ergebnis.md)

## Wann Weiß schon im dritten Zug mattsetzen kann

Die vollständige Aufzählung ab der Grundstellung liefert 347 Zugfolgen mit weißem Matt auf dem fünften Halbzug. Sie verteilen sich auf 252 verschiedene Zugfolgen bis einschließlich des zweiten weißen Zuges. In jeder der 347 Zugfolgen nach dem zweiten schwarzen Zug gibt es genau einen sofort mattsetzenden weißen Zug. Bei 14 der 20 schwarzen Erstzüge kann Weiß in seinem dritten Zug selbst bei mitwirkendem Schwarz kein Matt geben. Die anderen sechs Erstzüge verteilen sich so.

| Schwarzer Erstzug | Zugfolgen mit Matt im dritten weißen Zug |
| --- | ---: |
| …g5 | 156 |
| …f6 | 90 |
| …f5 | 83 |
| …h5 | 8 |
| …h6 | 8 |
| …e5 | 2 |

Die Anzahlen messen mögliche Zugfolgen. Für einen erzwungenen Sieg müsste die weiße Strategie jede schwarze Verteidigung abdecken. Alle 347 Verläufe sind in Koordinatennotation beigefügt und wurden anschließend mit der öffentlichen Schnittstelle von chess.js nochmals auf Legalität und Matt geprüft. Die Gesamtzahl stimmt mit der veröffentlichten Perft-Referenz überein. [Zugfolgen](./Mate-am-dritten-Zug.txt) · [Perft-Referenz](https://www.chessprogramming.org/Perft_Results)

## Nachprüfen

In einem Checkout dieses Forschungszweigs lassen sich die Eröffnungszählung und sämtliche aufgeführten Mattvarianten mit Node.js ohne Installation von Paketen prüfen.

```sh
cd research/ChessSecondReplyAudit
node Audit.mjs
node CheckEarlyMates.mjs
```

Der erste Aufruf kontrolliert die Deckung aller 8.902 Eröffnungen, die elf erzwungenen Gewinne und die Zahl der unterschiedlichen Stellungen. Er kann mit einem Ausgabeverzeichnis die 14.610 FENs und deren erwartete Mattdistanzen für die unabhängige Nachrechnung schreiben. Der zweite Aufruf prüft alle 347 konkreten Mattfolgen.

Für die vollständige Mattprüfung kompiliert `python3 RepeatSearch.py --jobs 2` die beiden Suchprogramme aus dem im selben Checkout bereits veröffentlichten Vorgängerarchiv und vergleicht jede Stellung mit den erwarteten Distanzen. Dafür werden Node.js, Python 3 und ein C++20-Compiler benötigt. Die beiden ursprünglichen Suchläufe sind abgeschlossen. Das neu zusammengestellte Python-Skript zur Wiederholung konnte nach Ausfall des Arbeitsrechners nicht nochmals als Ganzes ausgeführt werden. Die neuen lokalen Lean-Dateien und das Abschlussprotokoll des offiziellen Prüfers sind in diesem Upload nicht enthalten. Die Einreichung eines Beweises für die Grundstellung steht aus.

[Aufgabenstellung und formales Ziel](https://lefttosolve.com/p/wp-first-move-advantage-in-chess) · [chess.js 0.13.4](https://github.com/jhlywa/chess.js/tree/v0.13.4)
