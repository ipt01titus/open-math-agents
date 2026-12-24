# Kann Schwarz eine Niederlage vermeiden?

**R2.H2 bleibt offen.** In Lean ist bewiesen, dass diese Hypothese genau der Aussage entspricht, dass Schwarz aus der Grundstellung mindestens ein Remis erzwingen kann. Ihre Verneinung entspricht einer weißen Gewinnstrategie gegen jede schwarze Verteidigung. Eine einzelne Mattpartie entscheidet das also nicht.

[Aufgabe bei Left to Solve](https://lefttosolve.com/p/wp-first-move-advantage-in-chess.R2.H2) · [Definition von R2.H2](lean/OMAReductions/R_wp_first_move_advantage_in_chess_R2.lean) · [Schachregeln im Projekt](../ChessReset118/upstream/wp-first-move-advantage-in-chess.lean)

## Was geprüft wurde

| Frage | Ergebnis | Beleg |
| --- | --- | --- |
| Ist die Grenze 11.801 korrekt gezählt? | Ja. Der letzte zu prüfende mögliche Mattzug gegen Schwarz ist Halbzug 11.799. | [BlackH2.lean](lean/BlackH2.lean), Lean |
| Sind die drei Hypothesen für Schwarz verschieden stark? | R1.H2, R2.H2 und R3.H2 sind äquivalent. | [OtherReductions.lean](lean/OtherReductions.lean), Lean |
| Welche weißen Pläne muss man widerlegen? | Ein Zug je Stellung genügt. Für jeden solchen Plan genügt eine passende erfolgreiche Antwortfolge. | [Duel.lean](lean/Duel.lean) und [Lines.lean](lean/Lines.lean), Lean |
| Was lässt sich aus der Grundstellung absichern? | Die ersten drei weißen Züge in Lean. Die ersten zehn weißen Züge gegen alle 20 Eröffnungszüge in einer separaten Suche. | [SearchBridge.lean](lean/SearchBridge.lean) und [C++ mit Kontrollen](survival) |
| Kann Schwarz nach einer festen Anzahl eigener Schläge immer aufhören zu prüfen? | Nach 15 ja. Nach 14 kann Schwarz sogar nach einem erzwungenen Schlag sofort matt werden. | [BlackCaptures.lean](lean/BlackCaptures.lean) und [ForcedComplete.lean](lean/ForcedComplete.lean), Lean |
| Was müsste eine weiße Gewinnstrategie abdecken? | Mindestens 22.710 Zugfolgen im bis Halbzug 10 entfalteten Baum, wobei frühere Mattenden mitzählen. | [Rekursion in Lean und Auswertung in C++](counter) |

## Warum der Index stimmt

Bei positivem Index prüft R2.H2 zuerst, ob Schwarz matt ist. In einer laufenden Partie darf Schwarz ein verfügbares Remis reklamieren oder einen legalen Zug wählen. Nach einem weißen Zug muss die Bedingung für jede legale Wahl gelten. Der Index sinkt jeweils um eins. Bei null ist die Menge frei wählbar.

Der Startindex 11.801 erfasst daher die Grundstellung und die Stellungen nach 1 bis 11.800 Halbzügen. Am Ende ist Weiß am Zug. Schwarz kann dort nicht matt sein. Die in R2.H3 bewiesene Rangfunktion hat am Anfang höchstens den Wert 11.800 und sinkt auf den nötigen Fortsetzungen. Tote Stellungen sind remis. Der Beweis von `exact_nonloss` verwendet nur den schwarzen Teil der Zertifizierung und R2.H3. In der Rückrichtung liefert die tatsächliche Verteidigung alle endlichen Prüfungen. `exact_counterexample` verbindet die Verneinung über den bereits bewiesenen Angriffstest mit einem erzwungenen weißen Sieg.

## Von Plänen zu einzelnen Zugfolgen

Ein Plan wählt einen legalen Zug für jede Stellung mit Zugmöglichkeit. Er kennt Brett, Zugrecht, Rochaderechte und das Feld für en passant. Er sieht weder frühere Stellungen noch den Halbzugzähler. Der **Test** führt diese Informationen weiter. Eine solche Einschränkung der Zugwahl wäre bei beliebigen Spielen begründungsbedürftig. Hier ist beides in Lean bewiesen.

* Wenn Schwarz sich verteidigen kann, wählt es jeweils einen Zug beim kleinsten sicheren Halbzugzähler. Derselbe Zug genügt auch bei höheren Zählerständen, gegebenenfalls mithilfe einer Remisreklamation.
* Wenn Weiß gewinnen kann, wählt es den Angriff beim größten Zählerstand, für den das noch geht. Der Angriff bleibt bei kleineren Zählerständen wirksam. Eine streng fallende Funktion der Stellung schließt jede Wiederholung aus, sogar eine von Schwarz durch Ansage erreichbare. Ein zweiter Rang beschränkt die Länge.

Im **vereinfachten Test** darf Schwarz daher schon beim zweiten Auftreten einer Stellung oder bei ihrer möglichen Ansage erfolgreich abbrechen. Das ist kein zusätzlicher Remisanspruch in einer Schachpartie. Die Äquivalenz gilt für die Existenz einer Strategie aus der Grundstellung. Sie überträgt den Ausgang einer einzelnen Testpartie nicht unverändert auf die FIDE-Regeln.

[Lines.lean](lean/Lines.lean) formuliert den verbleibenden Beweis als endliche Liste erfolgreicher Zugfolgen mit höchstens 11.799 Halbzügen. Jede Folge deckt alle weißen Pläne ab, die an ihren weißen Entscheidungen genau die aufgezeichneten Züge wählen. Die schwarzen Züge dürfen von Folge zu Folge verschieden sein. **Die offene Aufgabe ist, alle weißen Pläne abzudecken** oder einen weißen Plan zu finden, der jeden schwarzen Plan besiegt.

Ein kleines Beispiel ist [KnightTest.lean](lean/KnightTest.lean). Nach 1. Sf3 Sf6 2. Sg1 könnte Schwarz mit 2…Sg8 zur Grundstellung zurückkehren. Dieser Zweig des Tests endet bereits nach drei Halbzügen. Lean prüft alle 16 Kombinationen aus den vier anfänglichen Springerzügen jeder Farbe. Für die eingeschränkte Suche nach einem weißen Gewinnplan kann man jeden Plan weglassen, der auf wenigstens eine solche Springerantwort sofort den eigenen Springer zurückzieht. Das sagt nichts gegen 1. Sf3 mit einer anderen Fortsetzung.

## Wie weit die konkreten Prüfungen reichen

[SearchBridge.lean](lean/SearchBridge.lean) beweist die Verteidigung gegen die ersten drei weißen Züge vollständig in Lean. Nach dem ersten weißen Zug antwortet Schwarz mit …Sh6. Nach einem Schlag folgt …gxh6, andernfalls …Sc6. Im ersten Fall kann Weiß im dritten Zug kein Schach geben. Im zweiten steht die bereits untersuchte Springerformation bereit. Zusätzlich beweist Lean, dass die stärkere Prüfung `Survives 10 initial.pos` den begrenzten Test `Held .black 21 initial` liefert.

Die [Schachsuche](survival/README.md) prüft diese stärkere Bedingung für zehn weiße Züge in C++. Dabei dürfen die schwarzen Antworten je nach weißem Spiel variieren. Zwei vollständige Läufe bestanden alle 20 Eröffnungszüge. Der protokollierte Lauf zählte 467.830.182 Aufrufe der Angriffssuche einschließlich Wiederholungen und verworfener Verteidigungen. Eine separate Kontrolle mit dem Python-Paket `chess` verglich 5.592 Auswertungen und 174.640 legale Züge. Die Übereinstimmung der Programme mit den Lean-Regeln ist nicht formal bewiesen. Unter dieser Voraussetzung hat Weiß keine Strategie, die gegen jede Verteidigung bis einschließlich zum zehnten eigenen Zug mattsetzt.

Die [zweite Rechnung](counter/README.md) zählt kurze Zugfolgen. Weiß wählt je einen Zug, Schwarz verzweigt über alle legalen Antworten. Die Rechnung lässt auch schlechte weiße Entscheidungen zu. Für die ersten 2, 4, 6, 8 und 10 Halbzüge liegen die Minima bei 20, 314, 719, 4.250 und 22.710 Blättern. Diese Zahlen sind Untergrenzen für einen möglichen weißen Gewinnbaum. Sie messen weder verschiedene Stellungen noch die Größe eines komprimierten Beweises. Die Zehn-Halbzug-Rechnung reicht bis zum fünften Zug beider Farben.

## Die Grenze von 15 eigenen Schlägen

[OwnCaptures.lean](lean/OwnCaptures.lean) zählt ausschließlich Schläge der verteidigenden Farbe. Gegnerische Schläge und beliebig viele weitere Züge innerhalb der Spielregeln werden vollständig berücksichtigt. Nach 15 eigenen Schlägen hat der Gegner nur noch den König. Umwandlungen ändern die Zahl der Figuren nicht. Damit ist der Test mit 15 Phasen exakt. [OwnOpening.lean](lean/OwnOpening.lean) beweist die erste Phase für beide Seiten. Die älteren Ergebnisse über [vier Schläge beider Farben zusammen](../ChessFourCaptures) verwenden einen anderen Zähler.

Die vier Beispielpartien wurden in Lean ab der Grundstellung geprüft. Die PGN-Dateien lassen sich separat nachspielen.

* [OwnCaptureExamples.pgn](experiment/OwnCaptureExamples.pgn) enthält zwei Partien, in denen nach dem 14. eigenen Schlag ein Damenmatt folgt. [SharpOutcome.lean](lean/SharpOutcome.lean) prüft auch den bisherigen Partieverlauf.
* [ForcedRecapture.pgn](experiment/ForcedRecapture.pgn) enthält zwei Partien, in denen der 14. eigene Schlag die einzige legale Antwort ist. In der ersten Partie folgen 28. Dg8+ Txg8 29. Sf7 matt. Weiß hat dann nur noch König und Springer. [ForcedHistory.lean](lean/ForcedHistory.lean) und [ForcedComplete.lean](lean/ForcedComplete.lean) beweisen, dass die Schlussfalle legal erreichbar ist und ab dem gezeigten Schach die Niederlage erzwungen wird.

Die Beispiele schließen einen bedingungslosen Abbruch nach 14 eigenen Schlägen für beliebige legale Verläufe aus. Sie lassen offen, ob eine bessere schwarze Verteidigung solche Stellungen stets vermeiden kann.

## Nachprüfen

Der Ordner liegt neben den früheren Untersuchungen im selben Forschungszweig. Die Skripte unten werden aus `research/ChessBlackH2` aufgerufen. Erforderlich sind Lean und Mathlib 4.33.1 mit gesetztem `LEAN_PATH`, für die anderen Prüfungen GNU C++17 und das Python-Paket `chess==1.11.2`.

```bash
sha256sum -c SHA256SUMS
bash verify.sh
python3 experiment/verify_own.py
python3 survival/counts.py
bash survival/reproduce.sh audit
bash survival/reproduce.sh ten
bash counter/verify.sh
(cd counter && python3 crosscheck.py)
```

Der Lean-Test verwendet einen leeren temporären Bauordner. Die Standardprüfung verwendet den früheren, auf die benötigten Mathlib-Importe gekürzten Kopf der Schachdatei. `bash verify.sh --full` verwendet bei vollständiger lokaler Mathlib die originale Importliste. Im unveränderten Aufgabenteil ist die offene Hauptvermutung mit einem Platzhalter deklariert. Der Test vergleicht den Aufgabentext mit dem Original und prüft die Abhängigkeiten der Ergebnisse. Keiner der geprüften Beweise verwendet diesen Platzhalter. Die [20 Axiomenberichte](Audit.log) aus [Audit.lean](lean/Audit.lean) dürfen nur `propext`, `Classical.choice` und `Quot.sound` enthalten.

### Quellen

* [R1](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/wp-first-move-advantage-in-chess.R1.lean), [R2](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/wp-first-move-advantage-in-chess.R2.lean), [R3](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/wp-first-move-advantage-in-chess.R3.lean) von @ipt01titus. Die Kopie von R2 ist unverändert. R1 und R3 erhalten lokal zwei zusätzliche Mathlib-Importe. `verify.sh` prüft die drei Git-Objektkennungen.
* [Beweis von R2.H3](https://github.com/lefttosolve2/open-math-agents/blob/97604e1d784e140e2524d01ca5008bff69c7757a/proofs/wp-first-move-advantage-in-chess.R2.H3.lean). [ChessBlockBudget.lean](../ChessReset118/lean/ChessBlockBudget.lean) und [BlackH2.lean](lean/BlackH2.lean) verwenden diese Rangfunktion unter eigenen Namensräumen.
* [Frühere Ergebnisse zu Wiederholungen und zum Halbzugzähler](../ChessReset118), [zum ersten Schlag](../ChessFirstCapture) und [zum zweiten Schlag](../ChessTwoCaptures) liefern die weiteren Lean-Abhängigkeiten.
