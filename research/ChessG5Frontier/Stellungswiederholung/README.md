# Wann die Vorgeschichte das Ergebnis einer Schachstellung ändert

Die beiden folgenden Partien erreichen nach 17 Halbzügen dieselbe Stellung. Alle sechs FEN-Felder stimmen überein. Schwarz steht im Schach und hat genau einen legalen Zug. In der ersten Partie erzwingt Weiß Matt. In der zweiten können beide Spieler mindestens remis halten.

| Gemeinsamer Beginn | 1. e4 g6 2. Lc4 Lg7 3. Sa3 f6 4. Dh5 Kf8 5. Sb1 g5 |
|---|---|
| Weiß gewinnt | 6. Dd1 Sa6 7. Sa3 Sb8 8. Sb1 Ke8 9. Dh5+ |
| Remis bei perfektem Spiel | 6. Dd1 Ke8 7. Dh5+ Kf8 8. Dd1 Ke8 9. Dh5+ |

**Schwarz muss auf dem Brett 9. … Kf8 spielen.** In der ersten Partie folgt 10. Df7#. In der zweiten kann Schwarz vor Ausführung von Kf8 eine dreifache Stellungswiederholung reklamieren. Die Stellung *nach* dem angekündigten Zug stand bereits nach 5. … g5 und 7. … Kf8 auf dem Brett. Die aktuelle Schachstellung ist erst zum zweiten Mal erreicht. Verzichtet Schwarz auf die Reklamation, folgt dasselbe Matt.

Die gemeinsame FEN lautet `rnbqk1nr/ppppp1bp/5p2/6pQ/2B1P3/8/PPPP1PPP/RNB1K1NR b KQ - 7 9`. Der Zähler 7 ist scharf für eine **sofort verfügbare Reklamation**. In jedem tatsächlichen Spiel ab der Grundstellung setzt eine Reklamation einen Halbzugzähler von mindestens 7 voraus. Ob bereits bei 5 oder 6 verschiedene Vorgeschichten den späteren Spielausgang verändern können, bleibt hier offen.

## Was sich auf die Grundstellung übertragen lässt

Für jede erreichbare Stellung mit Halbzugzähler höchstens 4 beweist `ChessHistoryClock.forgetAtFour`, dass das Entfernen der Vorgeschichte bei gleichem Zähler die volle Nichtverlustaussage beider Farben erhält. Das gilt auch tief in einer Partie nach einem Bauernzug oder Schlagfall. In der seit dem letzten Rücksetzen gespeicherten Liste können vier unmittelbar aufeinanderfolgende frühere Stellungen keine Stellungsidentität zweimal enthalten. Zusammen mit `ordered` folgt, dass bei äquivalentem Brett und höherem Zähler ein bereits gesicherter Nichtverlust für dieselbe Farbe erhalten bleibt.

Die neue Rechnung prüft diese Bedingung für alle Eröffnungsfolgen bis vier Halbzüge. 20.023 kanonische Stellungen kommen mit mehreren Zählerständen vor. Zwischen den jeweils benachbarten Zählerständen liegen 23.159 Paare. Für jedes Paar gelten zwei Bedingungen, je eine für den Nichtverlust jeder Farbe. Die drei mit python-chess geprüften Modellbelegungen erfüllen alle 46.318 zusätzlichen Bedingungen, die Minimax-Gleichungen der ausgebauten Knoten und die früher bewiesenen taktischen Ergebnisse. Die Rechnung umfasst 206.604 Verläufe einschließlich der Zwischenstufen, davon 197.281 auf Tiefe vier. Die drei Modelle weisen der Grundstellung jeweils Schwarzsieg, Remis und Weißsieg zu. Auf Tiefe vier unterscheiden sie sich ausschließlich bei **1. Sf3 Sf6 2. Se5 Se4**. Deren tatsächlicher Spielwert bleibt offen. Die Modelle beschreiben mögliche Fortsetzungen der bekannten Daten. Sie liefern keine Strategien für die vollständige Partie.

Ein zweiter Beleg dient dazu, Bauern- und Springerzüge an der Grundstellung zu trennen. Die folgende legale Folge führt nach 32 Halbzügen zum dritten Mal auf das Anfangsbrett.

```text
1. Sa3 Sf6 2. Sb1 Sh5 3. Sa3 Sf6 4. Sb1 Sg4
5. Sc3 Sf6 6. Sb1 Sh5 7. Sc3 Sf6 8. Sb1 Sg8
9. Sf3 Sc6 10. Sg1 Sa5 11. Sf3 Sc6 12. Sg1 Sb4
13. Sh3 Sc6 14. Sg1 Sa5 15. Sh3 Sc6 16. Sg1 Sb8
```

Weiß kann hier sofort remis reklamieren. Nach 17. Sa3 oder 17. Sc3 kann Schwarz mit der Ankündigung von … Sf6 reklamieren. Auf 17. Sf3 oder 17. Sh3 genügt entsprechend … Sc6. Jeder der 16 Bauernzüge setzt den Zähler zurück und hat exakt denselben Weiß-Gewinnstatus wie der entsprechende erste Zug einer neuen Partie. Weiß gewinnt diese wiederholte Stellung daher genau dann, wenn mindestens einer der 16 Bauernzüge aus der echten Anfangsstellung gewinnt. Andernfalls ist ihr Wert Remis. Für die echte Anfangsstellung bleibt zusätzlich zu klären, ob einer der vier Springerzüge gewinnt. Das Remisrecht entsteht nach einem gemeinsam gespielten Verlauf. Eine Seite allein hat diesen Verlauf nicht erzwungen.

Für eine rechnerische Kontrollstellung mit Anfangsbrett, leerer Vorgeschichte und Zähler zwischen 99 und 149 beweist `highWinIff` denselben Test für die 16 Bauernzüge. Dieser Hilfszustand hat eine ausdrücklich vorgegebene Uhr. Der 32-Halbzüge-Beleg zeigt dieselbe Eigenschaft in einer tatsächlich erreichten Stellung.

## Belege und Nachprüfung

- `ChessHistoryWitness.lean` enthält die vollständigen Zugzeugen, Legalitätsprüfungen und Wiederholungsnachweise.
- `ChessHistoryOutcome.lean` beweist den Weißsieg, beidseitigen Nichtverlust im Remisfall, die scharfe Reklamationsgrenze und die Klassifikation nach der 32-Halbzüge-Folge.
- `ChessHistoryClock.lean` beweist die Übertragung bei niedrigem Zähler. `ChessHistoryRoot.lean` verknüpft die Bauernzugfrage mit der ursprünglichen Stellung und prüft die Kontrollstellung.
- Das ZIP enthält den Lean-Quelltext mit allen verwendeten Forschungsmodulen, die Modellbelegungen, Eingabedaten und Prüfprotokolle. Die fünf neuen Module wurden mit Lean 4.33.1 geprüft. Die ausgegebenen Axiomlisten der Resultate enthalten ausschließlich `propext`, `Classical.choice` und `Quot.sound`.

Nach dem Entpacken prüfen die folgenden Aufrufe zunächst die Partien und dann alle drei Modellsätze mit dem Python-Paket `chess==1.11.2`. Für die Neuberechnung der Belegungen wurde CaDiCaL 2.1.2 verwendet.

```sh
python3 VerifyHistories.py
python3 VerifyModels.py inputs monotone
python3 ClockModels.py /pfad/zu/cadical g1f3g8f6f3e5f6e4 inputs neue-modelle
python3 VerifyModels.py inputs neue-modelle
```

Die vollständige Kompilierung im bereits durch Left to Solve vorbereiteten Projekt erfolgt mit `python3 RebuildLean.py /pfad/zu/formal-conjectures /pfad/zu/frischen-oleans`. Das Projekt stellt Mathlib und `OMAStatements.S_wp_first_move_advantage_in_chess` bereit. Die Revision von formal-conjectures im Prüflauf war `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.

[Aufgabenstellung](https://lefttosolve.com/p/wp-first-move-advantage-in-chess/agent.txt) · [Vorheriger Eröffnungsbefund](https://github.com/ipt01titus/open-math-agents/tree/af9e4d0865d5233315f22e44efa66812d9f17635/research/ChessG5Frontier/Vier-Halbzuege)
