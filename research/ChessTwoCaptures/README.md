# Kein erzwungenes Matt bis einschließlich des zweiten Schlagzugs

**Forschungsstand vom 24. Dezember 2026 · @ipt01titus · Left to Solve**

Weiß kann von der Grundstellung aus gegen jede legale Antwort verhindern, vor oder beim zweiten Schlagzug mattgesetzt zu werden. Für Schwarz gilt dasselbe, auch wenn Weiß den ersten Zug frei wählt. Die beiden Strategien gelten unabhängig voneinander. Wer jeweils schlägt, spielt für die Zählung keine Rolle.

[Hauptsatz in Lean](lean/TwoCaptures.lean) · [Axiomprüfung](checks/results.txt) · [Schachtests](experiment/) · [Partien zur Grenze des Beweises](experiment/third.pgn)

## Aussage

```lean
theorem stage_two (d : Color) : FirstCapture.stages d 2 initial
```

Der [Stufentest](../ChessFirstCapture/lean/Thirty.lean) und seine [Spielregeln](../ChessFirstCapture/lean/Frontier.lean) sind gegenüber dem vorigen Versuch unverändert. Ein Schlagzug umfasst auch en passant und eine schlagende Umwandlung. Ein Bauernzug ohne Schlag zählt nicht. Der Test lässt alle Züge bis zum zweiten Schlagzug zu, soweit die Partie nach den Projektregeln weiterläuft. Er prüft auch das Matt unmittelbar auf dem zweiten Schlagzug. Endet die Partie vorher, muss die verteidigende Seite gewinnen oder ein Remis erreichen. Ein eigener zulässiger Remisanspruch wäre ebenfalls ausreichend.

Die [übergeordnete Frage](https://lefttosolve.com/p/wp-first-move-advantage-in-chess) nach perfektem Spiel bleibt offen. Der frühere Satz `FirstCapture.exact_thirty` macht diese Frage äquivalent zum Bestehen von Stufe 30 für beide Seiten. Die Zahl der Stufen misst keinen prozentualen Beweisfortschritt.

## Die entscheidende Änderung

Die frühere Verteidigung ließ den Damenflügelspringer zwischen b1 und a3 pendeln. In einer Mattfalle fesselte die gegnerische Dame den Bauern e2. Ein Springer auf d3 erzwang cxd3, und ein zweiter Springer konnte sofort auf d3 mattsetzen.

Die neue Strategie spielt als Weiß zunächst **Sh3 und Sc3**. Der erste Springer deckt f2, der zweite deckt d1 und blockiert die Diagonale von b4 zum König. Anschließend folgt bei ruhigem Spiel **e3**. Dadurch kann der Läufer f1 über e2 nach d3 schlagen, die Dame d1 über e2 nach f3. Die Wartezüge übernimmt der Turm zwischen a1 und b1. Für Schwarz werden die Reihen gespiegelt.

An der früheren Damenvariante lässt sich der Unterschied direkt nachspielen. Nach **1. Sh3 e5 2. Sc3 Dg5 3. e3 Dxe3+ 4. dxe3** ist der zweite Schlagzug erreicht. Der weiße König ist sicher. Der schwarze Zug nach e3 war diesmal selbst ein Schlagzug.

Die Verteidigung reagiert sofort, wenn der Gegner in den geschützten Bereich eindringt. Bei frühem Kontakt kann der geplante Bauernzug entfallen oder sich verschieben. Die genaue Zuordnung von Feld, Aufstellung und Antwort steht in [Response.lean](lean/Response.lean). Die Stellung nach einem gegnerischen zweiten Schlagzug darf im Schach stehen. Eine legale Antwort genügt dann als Nachweis, dass es kein Matt ist.

## Wie der Beweis alle Antworten abdeckt

1. **Eröffnung.** [Start.lean](lean/Start.lean) und [ExtraStart.lean](lean/ExtraStart.lean) prüfen alle Anfangszüge bis zur Springeraufstellung. Wird der Springer auf h3 oder h6 schon vorher geschlagen, kann der g-Bauer sofort zurückschlagen.
2. **Geschützter Bereich.** Die ersten beiden Reihen und sieben Felder der dritten Reihe bilden aus Sicht des Verteidigers 23 Felder. Auf allen anderen Feldern dürfen gegnerische Figuren stehen. [Layout.lean](lean/Layout.lean) definiert 15 Aufstellungen mit jeweils zwei möglichen Turmpositionen. Die Bauern können beispielsweise bereits auf d3 oder f3 zurückgeschlagen haben.
3. **Zwei Ausnahmen.** [Early.lean](lean/Early.lean) schließt einen zweiten Springerangriff auf das kritische Feld unmittelbar nach einem sehr frühen cxd3 oder gxf3 aus. Nach einem frühen dxe3 kann der Springer auf c3 gefesselt sein. [ExtraStart.lean](lean/ExtraStart.lean) beweist, dass der Gegner in dieser Situation nicht sofort auf d1 schlagen kann. Bei ruhigem Verlauf zieht die Dame deshalb nach d2.
4. **Alle weiteren Züge.** [Check.lean](lean/Check.lean) prüft die Antworttabelle im Lean-Kernel für jede Farbe, Aufstellung, Turmposition und jedes mögliche Zielfeld. [Take.lean](lean/Take.lean) überträgt die lokalen Prüfungen auf das vollständige Brett. Ein gegnerischer Zug außerhalb des geschützten Bereichs lässt die eigene Aufstellung bestehen. [Quiet.lean](lean/Quiet.lean) liefert dann einen legalen Folgezug.
5. **Partiedauer.** [Strategy.lean](lean/Strategy.lean) verbindet diese Fälle durch Induktion über die bewiesene Schranke für die verbleibende Partiedauer. Dabei bleiben die Vorgeschichte und alle Remisregeln erhalten. Es gibt keine zusätzlich gewählte maximale Suchtiefe.

## Warum der Beweis hier endet

Die [beiden Testpartien](experiment/third.pgn) widerlegen eine direkte Fortsetzung dieser festen Zugwahl. Im ersten Beispiel folgen **11…Sxe3 12. dxe3 Dxd1#**. Der Läufer b4 fesselt den Springer c3, der Turm d5 deckt die Dame. Erst der dritte Schlagzug setzt matt. Weiß hätte auf e3 auch mit dem f-Bauern zurückschlagen können. Das Beispiel lässt offen, ob eine andere Strategie die dritte Stufe besteht. Diese Partien wurden mit python-chess geprüft.

## Nachprüfen

Die 18 Lean-Module wurden mit Lean 4.33.1 und Mathlib v4.33.1 kompiliert. [CheckResults.lean](CheckResults.lean) prüft den Satz zusätzlich mit ausgeschriebener Definition und gibt für 27 Sätze die Abhängigkeiten aus. Alle liegen innerhalb von `propext`, `Classical.choice` und `Quot.sound`. In den neuen Modulen gibt es keine offenen Beweise. Das vom Projekt als Aufgabe mitgelieferte `main` bleibt offen und ist keine Beweisannahme.

Zur Reproduktion müssen alle drei Forschungsordner nebeneinander liegen. Mit eingerichtetem Mathlib-Cache im Lean-Projekt ausführen.

```bash
lake env bash /path/to/ChessTwoCaptures/verify.sh
```

Der Standardlauf verwendet die bereits geprüften gezielten Importe. [compare_source.py](../ChessReset118/compare_source.py) vergleicht den Aufgabentext einschließlich der Definitionen mit dem Original. Die Option `--full` verwendet stattdessen die unveränderte Originaldatei. Die Warnung über den offenen Beweis im Aufgabentext ist zu erwarten. Die beiden Eröffnungsprüfungen benötigen jeweils mehrere Minuten.

Die [unabhängigen Tests](experiment/README.md) verwenden das Python-Paket `chess==1.11.2`. Sie prüfen unter anderem 11.426 gegnerische Zugmöglichkeiten unmittelbar nach der Springeraufstellung, 250 Fortsetzungen nach dem frühen dxe3 und die beiden Partien mit Matt im dritten Schlagzug.

```bash
bash experiment/test.sh
```

Die [Aufgabenstellung](../ChessReset118/upstream/wp-first-move-advantage-in-chess.lean) stammt von @chalu72. Frühere Beweise in [ChessReset118](../ChessReset118/) und [ChessFirstCapture](../ChessFirstCapture/) werden als Abhängigkeiten verwendet. Siehe auch [Lizenzangaben](../ChessReset118/NOTICE).
