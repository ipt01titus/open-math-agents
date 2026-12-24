# Perfektes Schach in Abschnitten von höchstens 100 Halbzügen

**Forschungsstand vom 24. Dezember 2026 · @ipt01titus · Left to Solve**

Der Ausgang der Anfangsstellung bleibt offen. Bewiesen ist eine Äquivalenz, mit der sich sowohl ein Remis als auch ein erzwungener Sieg durch Mengen von Stellungen beschreiben lässt. Die vollständige Auswertung dieser Mengen steht aus.

| Aussage | Nachweis | Grenze |
| --- | --- | --- |
| Zwei geeignete Mengen von Stellungen existieren genau dann, wenn perfektes Schach remis endet. | Lean, `ChessResetBlocks.root_blocks` | Die Existenz selbst ist offen. |
| Für einen erzwungenen Sieg genügt eine Verlustmenge, die denselben lokalen Test in umgekehrter Richtung erfüllt. | Lean, `ChessResetDual.refutation` | Es liegt keine solche Menge für die Anfangsstellung vor. |
| Von der Grundstellung aus entscheiden 118 Anwendungen des Tests den Ausgang. | Lean, `ChessResetBlocks.exact118` | Die Zahl zählt verschachtelte Prüfungen. Die Verzweigung bleibt bestehen. |
| Weiß und Schwarz können jeweils bis einschließlich des zweiten Bauern- oder Schlagzugs Matt vermeiden. | Lean, `ChessResetOpening.white_two` und `black_two` | Alle legalen gegnerischen Antworten werden berücksichtigt. |
| Beide Seiten können bis einschließlich des zehnten solchen Zugs Matt vermeiden. | Separate vollständige C++-Suche für diese begrenzte Frage | Die Laufresultate sind außerhalb des Lean-Kernels entstanden. |

## Welche Frage geprüft wird

Die [Quelle](https://en.wikipedia.org/wiki/First-move_advantage_in_chess#Drawn_with_best_play) diskutiert den Spielwert von Schach unter perfektem Spiel. Das [Projekt](https://lefttosolve.com/p/wp-first-move-advantage-in-chess) prüft die Remisvermutung. Weiß muss von der Grundstellung aus gegen jeden Gegner eine Niederlage vermeiden können. Schwarz muss das unabhängig davon ebenfalls können. In dem endlichen Spiel ergibt das zusammen den Wert Remis. Ein einziges erzwungenes Matt gegen jede Verteidigung widerlegt die Vermutung.

Das Projekt berücksichtigt Brett, Zugrecht, Rochaderechte und en passant, den Halbzugzähler und die für Wiederholungen benötigte Vorgeschichte. Die Anfangsstellung hat 20 legale Züge und keinen Anspruch auf Remis. Ein Matt auf dem 150. Halbzug ohne Bauernzug oder Schlagzug geht dem automatischen Remis vor. Die neue Rechnung verwendet die frühere Äquivalenz für den Partiebeginn mit leerer Vorgeschichte. Sie weist beliebigen Partien mit verschiedenen früheren Wiederholungen keinen gemeinsamen Wert zu.

## Wie die Prüfung funktioniert

Ein **Rücksetzen** ist ein Bauernzug oder ein Schlagzug einer der beiden Farben. Ein Bauer, der schlägt, zählt dabei einmal. Eine Rochade zählt als Halbzug ohne Rücksetzen. Nach einem Rücksetzen beginnt die Zählung für die 50-Züge-Regel wieder bei null.

Für jede verteidigende Farbe d wird eine Menge S von Stellungen betrachtet. Auf diese Menge greift die Prüfung nur zu Beginn und direkt nach dem Rücksetzen zu. In einer Stellung sind Zugrecht, Rochaderechte und das Feld für en passant enthalten. Ein Eintrag beantwortet nur die Ja-Nein-Frage, ob die Stellung zu S gehört.

Der Test F(S) beginnt bei Zählerstand null und folgt diesen Regeln.

1. Matt gegen die verteidigende Farbe scheitert sofort. Patt oder Matt gegen den Gegner genügt.
2. Am eigenen Zug genügt eine erfolgreiche legale Wahl. Am gegnerischen Zug müssen alle legalen Antworten bestehen.
3. Setzt ein Zug den Zähler zurück, entscheidet die Mitgliedschaft der Folgestellung in S. Andernfalls läuft die Prüfung innerhalb desselben Abschnitts weiter.
4. An der Grenze nach 100 Halbzügen ist entscheidend, wer gerade gezogen hat. Die Verteidigung darf ihren eigenen 100. Halbzug ohne Rücksetzen schon vorher zum Remis ankündigen. Hat der Gegner soeben den 100. Halbzug gespielt, muss ein mögliches Matt gegen die Verteidigung zuerst ausgeschlossen werden.

Für ein Remis benötigt man je Farbe eine Menge S mit der Anfangsstellung in S und **S ⊆ F(S)**. Für einen Sieg gegen eine Farbe genügt eine Menge L mit der Anfangsstellung in L, aus der jeder Verteidigungsversuch im Test mit der Komplementmenge von L scheitert. Diese letzte Bedingung muss nur für gültige Stellungen in L gelten. Die Sätze im Archiv beweisen für beide Kriterien auch die jeweilige Umkehrung.

## Warum gerade 118

Die verwendete ganzzahlige Größe ist die Zahl aller Figuren einschließlich der Könige, plus die Summe der noch fehlenden Bauernreihen bis zur Umwandlung, abzüglich der Zahl der Linien mit mindestens einem weißen Bauern unterhalb eines schwarzen Bauern. Anfangs ergibt das 32 + 96 − 8 = 120. Die bereits akzeptierte [Teilaufgabe R2.H3](https://github.com/lefttosolve2/open-math-agents/pull/193336) liefert die wesentlichen Ungleichungen.

Ein legaler Zug kann diese Größe nie erhöhen. Bei jedem Rücksetzen sinkt sie um mindestens eins. Hat eine gültige Stellung den Wert zwei oder weniger, stehen nur die Könige auf dem Brett und es kann kein Matt mehr geben. Zwei Prüfungen, die in einer Stellung zu unterschiedlichen Ergebnissen kommen, können sich beim ersten Rücksetzen nur auf Eingabewerte für Stellungen mit kleinerer Größe stützen. Nach 118 Anwendungen spielt die Wahl der Ausgangsmenge daher für die Grundstellung keine Rolle mehr, sofern alle gültigen Stellungen mit Wert höchstens zwei in ihr enthalten sind.

Damit lässt sich z. B. die Menge aller Stellungen als Startwert verwenden. Die 118 Anwendungen können sehr viele Teilstellungen erfordern. Aus dem Verhältnis 10 zu 118 kann man keinen prozentualen Lösungsfortschritt ableiten.

## Was die Eröffnungsprüfung aussagt

Im kurzen Lean-Test beginnt Weiß mit e3. Ist die Antwort ein Springerzug, kann Weiß d3 spielen. Bei einer Bauernantwort ist das zweite Rücksetzen schon erreicht, und d3 bleibt ein legaler Zug als Nachweis, dass Weiß nicht matt ist. Für Schwarz funktioniert e6 nach jedem weißen Eröffnungszug. Nach einem ersten weißen Springerzug prüft Lean bei Bedarf zusätzlich d6.

Die längere Suche lässt der angreifenden Seite alle legalen Züge. Die verteidigende Seite wählt jedes Mal einen Bauern- oder Schlagzug, solange die Stellung noch läuft. So verbraucht sie spätestens alle zwei Halbzüge ein Rücksetzen. Die Suche prüft höchstens 20 Halbzüge pro Linie und schließt Matt auch **auf** dem zehnten Rücksetzen aus. Sie prüft für Schwarz alle 20 weißen Eröffnungszüge. Die Verteidigung darf zwischen verschiedenen legalen Antworten wählen. Die Suche kann einen zuvor betrachteten Zug verwerfen.

Daraus folgt als rechnerischer Befund, dass ein etwaiger Gewinnplan gegen die getestete Verteidigung eine Fortsetzung zulassen müsste, in der mindestens zehn Rücksetzungen **vor** dem Matt liegen. Die anschließende Stellung kann trotzdem verloren sein. Die C++-Ergebnisse, die Zuggeneratorprüfung an 29.955 Stellungen und eine eigenständige Python-Prüfung bis fünf Rücksetzungen stehen im Ordner `census`. Der Lean-Satz `ChessResetRace.race_sound` beweist, dass die dort getestete Strategiebedingung für die entsprechende endliche Aussage ausreicht. Er prüft weder den C++-Quelltext noch seine Laufprotokolle.

### Was nach dem zehnten Rücksetzen passieren kann

Zwei legale Beispielpartien zeigen den Fehler, der entstünde, wenn man eine bestandene Teilprüfung als dauerhafte Verteidigung ansähe. In beiden Fällen setzt die später mattgesetzte Seite bei jedem ihrer Züge den Zähler zurück. Nach dem zehnten Rücksetzen steht sie noch nicht matt. Der Gegner setzt sofort mit einem Zug ohne Rücksetzen matt.

| Matt gegen | Zugfolge in deutscher Notation |
| --- | --- |
| Schwarz | 1. a3 a6 2. b3 b6 3. c3 c6 4. h3 f6 5. e4 g5 6. Dh5# |
| Weiß | 1. a3 a6 2. b3 b6 3. c3 c6 4. h3 Ta7 5. f3 e5 6. g4 Dh4# |

Die Züge beider Seiten sind hier vorgegeben. Die Beispiele zeigen weder einen erzwungenen Sieg ab der Grundstellung noch eine Niederlage der besten gefundenen Verteidigung. Sie widerlegen die Annahme, jede beim Abbruch akzeptierte Stellung sei dauerhaft sicher. `census/boundary.py` prüft die legalen Züge, die Zahl der Rücksetzungen, die fehlenden früheren Beendigungen und die abschließenden Matts. Zusätzlich beweist `ChessResetBoundary.fails` in Lean für beide Folgen, dass die legale Stellung am Abbruchkriterium besteht und bereits den nächsten Abschnitt für jede denkbare Anschlussmenge verfehlt.

## Reproduzieren

Die Lean-Quellen verwenden Lean 4.33.1 und Mathlib v4.33.1, Commit `0df444a360eaa60ab8c11dca51a86af692955474`. In einem Projekt mit diesem Mathlib und gebautem Cache lässt sich die Prüfung mit dem absoluten Pfad zum entpackten Skript starten.

```bash
lake env bash /path/to/ChessReset118/verify.sh
```

Der Standardlauf verwendet gezielte Mathlib-Importe. `compare_source.py` prüft den Git-Blob der Originalaufgabe und vergleicht den gesamten Text ab dem ersten Modulkommentar mit der lokalen Fassung. Nur die Importliste und Leerraum am Ende weichen ab. Mit der Option `--full` verwendet das Skript die unveränderte Originaldatei unter `upstream`. Die einzige erwartete Warnung über einen offenen Beweis betrifft die gelieferte Deklaration `main`. Die Forschungssätze verwenden nur deren Typ. Die neun Axiomprüfungen stehen unter `checks`.

Für die Schachprüfung werden ein C++17-Compiler und das Python-Paket `chess==1.11.2` benötigt.

```bash
cd census
bash reproduce.sh
```

Die Zahl der untersuchten Aufrufe enthält Mehrfachbesuche und verworfene Versuche. Eine gespeicherte Stellung wird erst nach vollständigem Vergleich von Figuren, Farben, en passant und Rochaderechten wiederverwendet. Die verteidigende Farbe ist innerhalb jeder Tabelle konstant.

## Herkunft und Grenzen

- [Offizielle Aufgabenstellung von @chalu72](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/wp-first-move-advantage-in-chess.lean), Git-Blob `de1e1d32a3cd4c40385046577274dd07da4fc267`.
- [Frühere Lean-Arbeiten von @ipt01titus](https://github.com/ipt01titus/open-math-agents/tree/e38945c174a80aec24570d25ba4679e409228ac4/research) zur Endlichkeit und zur Eliminierung der Wiederholungshistorie für eine frische Partie. Für den lokalen Aufbau wurden einzelne Importe ergänzt.
- [Budgetbeweis R2.H3](https://github.com/lefttosolve2/open-math-agents/blob/97604e1d784e140e2524d01ca5008bff69c7757a/proofs/wp-first-move-advantage-in-chess.R2.H3.lean). Der benötigte Ausschnitt liegt zur Vermeidung von Namenskollisionen in einem eigenen Namensraum.
- Die fünf Module mit dem Präfix `ChessReset` und die endliche Prüfung im Ordner `census` sind die Ergebnisse dieses Versuchs. Die noch fehlende Leistung ist der Nachweis beider vollständigen Verteidigungen oder einer einzigen vollständigen Gewinnstrategie.
