# Kann der erste Schlagzug schon mattsetzen?

**Forschungsstand vom 24. Dezember 2026 · @ipt01titus · Left to Solve**

Weiß und Schwarz können von der Grundstellung aus jeweils verhindern, dass sie vor oder beim ersten Schlagzug mattgesetzt werden. Das gilt gegen jede legale Antwort, auch wenn vorher viele Bauern ziehen. Die beiden Verteidigungen sind voneinander unabhängig. Der [Spielwert der Grundstellung](https://lefttosolve.com/p/wp-first-move-advantage-in-chess) bleibt offen.

[Lean-Beweis](lean/Frontier.lean) · [30 Abschnitte](lean/Thirty.lean) · [Vier Beispielpartien als PGN](experiment/examples.pgn) · [Prüfprotokoll](checks/replay.txt) · [Vorheriger Versuch mit 118 Abschnitten](../ChessReset118)

## Eine Verteidigung für den ersten Abschnitt

Aus Sicht von Weiß beginnt die Verteidigung mit **1. Sh3**. Dieser Springer deckt f2. Der andere Springer pendelt zwischen b1 und a3. Sobald ein gegnerischer Stein auf eines der folgenden Felder zieht, hat Weiß eine legale Schlagantwort.

| Zielfeld | Antwort von Weiß |
| --- | --- |
| c2, d2 oder e2 | Die Dame schlägt von d1. |
| f2 | Der Springer schlägt von h3. |
| g2 | Der Läufer schlägt von f1. |
| d3 | Der c-Bauer schlägt von c2. |
| f3 | Der g-Bauer schlägt von g2. |

Bis zum ersten Schlagen bleibt die eigene Bauernreihe geschlossen. Nur gegnerische Springer können auf die Grundreihe gelangen. Die Bauern d2, e2 und f2 blockieren die langen Angriffslinien zum König. Auf d3 und f3 lässt die Strategie keinen Gegner stehen. Ein Springer darf beim Pendeln auch eine gegnerische Figur schlagen. Für Schwarz werden die Reihen gespiegelt. Lean prüft den schwarzen Beginn mit …Sh6 nach jedem der 20 weißen Anfangszüge.

Der Abschnitt endet beim ersten Schlagzug **einer beliebigen Farbe** oder bei früherem Partieende. Schlägt der Gegner zuerst und bietet dabei Schach, dient die legale Schlagantwort als Beleg, dass dieser Zug kein Matt ist. Ein normales Partieende unterliegt weiterhin den Projektregeln einschließlich Remisansprüchen, Wiederholung, toter Stellung und Mattvorrang.

## Wo das Pendeln scheitert

In der ersten [Beispielpartie](experiment/examples.pgn) spielt Schwarz einen Turm nach e3 und fesselt den e-Bauern. Auf **14…Sd3+** bleibt Weiß genau **15. cxd3**. Das ist der erste Schlagzug. Schwarz setzt mit **15…Dxd1#** matt. Durch das Räumen von c2 deckt der Läufer auf a4 nun die Dame auf d1. Die schwarze Verteidigung scheitert in der gespiegelten Partie ebenso.

Lean prüft für beide langen Partien alle Züge, die Einhaltung der Strategie bis zum Schach, die fehlenden Remisansprüche und den erzwungenen Gewinn ab dem Schach. Die beiden kürzeren Partien mit Springermatt im zehnten Zug sind getrennte Tests mit python-chess. Diese Gegenbeispiele widerlegen das feste Pendeln als allgemeine Remisstrategie. Eine andere Verteidigung kann früher abweichen.

## Was 30 Abschnitte bedeuten

`stages d n g` verlangt, dass die Farbe d in der Partie g eine Niederlage bis einschließlich des n-ten Schlagzugs verhindern kann. Am Endpunkt wird ein Matt noch gezählt. Zwischen Schlagzügen bleiben alle legalen Züge und die vollständige Vorgeschichte erhalten. Bei Umwandlung bleibt die Anzahl der Figuren erhalten, sofern kein Stein geschlagen wird. Auch en passant verringert sie um eins.

Aus 32 Figuren werden nach höchstens 30 Schlagzügen zwei Könige. Das Materialargument und die Erhaltung beider Könige stammen aus früheren Lean-Beweisen. Daher ist das Projektziel genau dann erfüllt, wenn beide Farben den Test für 30 bestehen. Der vorliegende Beweis zeigt den Test für **einen** Schlagzug. In der [Fortsetzung](../ChessTwoCaptures) ist inzwischen auch der zweite Schlagzug für beide Farben bewiesen. Die Anzahl der Abschnitte misst keinen prozentualen Lösungsfortschritt.

Beim [vorherigen Test](../ChessReset118) beginnt nach jedem Bauern- oder Schlagzug ein neuer Abschnitt. Hier zieht ein Bauer ohne Schlag innerhalb desselben Abschnitts weiter. Die geringere Abschnittszahl belegt keine kürzere Rechenzeit.

| Lean-Satz | Inhalt |
| --- | --- |
| [FirstCapture.capture_frontier](lean/Frontier.lean) | Die Verteidigung funktioniert bis zum ersten Schlagzug. Bei gegnerischem Schach am Endpunkt gibt es eine Schlagantwort. |
| [FirstCapture.stage_one und exact_thirty](lean/Thirty.lean) | Beide Farben bestehen Stufe eins. Stufe 30 für beide ist äquivalent zur ursprünglichen Aussage. |
| [ChessShuttle.sharp](lean/PolicyLine.lean) | Zwei konkret erreichbare Partien widerlegen die Fortsetzung der Strategie. |
| [FirstCapture.separation](lean/Separation.lean) | In den beiden erreichten Schachstellungen ist die erste Stufe wahr und die zweite falsch, auch wenn die Verteidigung ab dort frei wählen darf. |
| [FirstCapture.necessary_exit](lean/Exit.lean) | Kann eine Farbe keine Niederlage verhindern, gibt es eine erreichbare Stellung unmittelbar nach dem ersten Schlagen mit Zähler null, in der diese Farbe noch nicht matt ist und trotzdem keine Niederlage verhindern kann. |

## Nachprüfen

Die Module verwenden Lean 4.33.1, Mathlib v4.33.1 und `chess==1.11.2` für die separaten Python-Tests. Beide Forschungsordner müssen wie in diesem Zweig nebeneinander liegen. Mit eingerichtetem Mathlib-Cache im Lean-Projekt ausführen.

```bash
lake env bash /path/to/ChessFirstCapture/verify.sh
```

Der [Prüflauf](verify.sh) baut die importierten Module frisch auf, kontrolliert die Axiome von 21 Sätzen und vergleicht die Ergebnisse der beiden Python-Tests mit den gespeicherten Werten. Die vier Partien können zusätzlich aus dem Lean-Quelltext und den kürzeren Testfolgen erzeugt und verglichen werden.

```bash
cd /path/to/ChessFirstCapture
python3 -B experiment/lines.py | diff -u experiment/examples.pgn -
```

Die einzige erwartete Warnung über einen offenen Beweis gehört zu `main` in der gelieferten Aufgabenstellung. Die Äquivalenzen benutzen nur den Typ von `main`. Kein geprüfter Satz beruht auf diesem offenen Beweis. Der Standardlauf vergleicht das Original mit der Fassung mit gezielten Mathlib-Importen. Die Option `--full` lädt die unveränderte Originaldatei aus dem benachbarten Ordner. Das Protokoll dokumentiert den Standardlauf.

Die [Aufgabenstellung](../ChessReset118/upstream/wp-first-move-advantage-in-chess.lean) stammt von @chalu72. Die beiden wiederverwendeten Module [ChessHistorySearch](../ChessReset118/lean/ChessHistorySearch.lean) und [ChessBlockBudget](../ChessReset118/lean/ChessBlockBudget.lean) enthalten die früheren Beweise zu legalen Zügen, endlicher Spieldauer, Figurenanzahl und Königen. Siehe auch [Herkunft und Lizenz](../ChessReset118/NOTICE).
