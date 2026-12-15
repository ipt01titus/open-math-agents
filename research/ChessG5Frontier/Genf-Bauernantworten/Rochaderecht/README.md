# Wie das Rochaderecht den Ausgang verändern kann

**Zwei legale Partien erreichen vor dem 95. Zug dieselbe Figurenaufstellung. Mit dem Recht zur kurzen Rochade gewinnt Weiß sofort. Ohne dieses Recht endet die Partie bei perfektem Spiel remis.** Das Beispiel zeigt, weshalb eine Suche nach dem Spielwert die Rochaderechte berücksichtigen muss. Es gibt zugleich eine Richtung, in der sich ein Beweis von einer Stellung auf eine andere übertragen lässt.

[Beide Partien nachspielen](Vergleich.pgn) · [Lean-Beweise](Rochaderecht.lean) · [Prüfprotokoll](Lean-Pruefung.txt) · [Alle Fälle](Ergebnisse.json)

![Links die Stellung mit Weiß am Zug, rechts das Matt nach der kurzen Rochade.](Stellung.svg)

## Wie die zwei Partien entstehen

In der ersten Partie zieht Weiß **1. Sh3 Sa6 2. Sg5 Sb8 3. Sf3 Sc6**. In der zweiten Partie folgt **1. Sf3 Sa6 2. Tg1 Sb8 3. Th1 Sc6**. Der Turm ist zurück auf h1, aber das Recht zur kurzen Rochade ist erloschen. Vom vierten Zug bis einschließlich 94. … Kf3 spielen beide Seiten in beiden Partien dieselben Züge. Sie sind eigens für diesen Vergleich konstruiert. Die vorangegangenen Züge müssen legal sein und dürfen Fehler enthalten.

Vor dem 95. Zug steht der Halbzugzähler jeweils bei 99. Die früheren Stellungen kamen jeweils höchstens einmal vor, wenn Figuren, Zugrecht und Rochaderechte zusammen verglichen werden. Eine Wiederholungsreklamation spielt hier keine Rolle.

| Wahl von Weiß | Zahl der Züge | Folge |
|---|---:|---|
| 95. 0–0# | 1, nur mit Recht | Der Turm setzt von f1 aus matt. |
| Pattzüge | 9 | Die Partie endet sofort remis. |
| Übrige Züge | 44 | Schwarz kann bei 100 Halbzügen sofort Remis beanspruchen. |

Weiß kann auch selbst vor dem Ausführen eines geeigneten angekündigten Zuges Remis beanspruchen. Ohne Rochaderecht garantiert somit jede Seite mindestens ein Remis. In der zweiten PGN-Partie macht Weiß 95. Tf1+ und Schwarz reklamiert. Nach der Rochade schützt der König auf g1 den Turm auf g2. Nach Tf1+ ist Kxg2 die einzige legale Antwort auf das Schachgebot. Schwarz kann stattdessen sofort Remis beanspruchen.

## Vollständige Partien vergleichen

Der Satz `ChessCastleOrder.transfer` behandelt die gesamte Restpartie. Die Ausgangsstellung für den Nachweis und die Zielstellung müssen dieselbe Figurenaufstellung, dieselbe Zugfarbe und dasselbe gespeicherte En-passant-Feld haben. Für die zu schützende Seite dürfen Rochaderechte hinzukommen, für die Gegenseite dürfen Rechte entfallen. Der Halbzugzähler darf steigen. Wenn die geschützte Seite im Ausgangsfall eine Niederlage verhindern kann, kann sie es auch im Zielfall.

Für die Ausgangshistorie genügt, dass in der Liste der früheren Stellungen keine Kombination von Figurenaufstellung und Zugrecht doppelt vorkommt. Der allgemeine Satz verwendet die schwächere Voraussetzung `Sparse`. An die Zielhistorie stellt er keine solche Bedingung. Die Voraussetzungen sind wichtig, weil eine bereits bestehende Remismöglichkeit durch Stellungswiederholung sonst verloren gehen könnte.

Der Beweis überträgt einen angenommenen gegnerischen Mattzwang in Gegenrichtung. Die frühere Arbeit `ChessSingleVisits` begründet, wann dies ohne die gesamte Liste früherer Stellungen zulässig ist. Beim Wegfall der Rochade darf kein zusätzliches Patt entstehen. Solange der König sicher steht, kann der beteiligte Turm von der Ecke ein Feld Richtung Brettmitte ziehen. Dabei öffnet er keine bisher durch sein Eckfeld versperrte Angriffslinie. Der Satz `stalemate_iff` zeigt sogar, dass die Pattentscheidung unter diesen Bedingungen von den Rochaderechten unabhängig ist.

Das Beispiel oben widerlegt die Umkehrung des Übertragungssatzes. Der Satz `root_sufficient` wendet ihn auf die Grundstellung an. Für einen Remisbeweis würde es genügen, für jede Farbe separat Nichtverlust zu beweisen, wenn nur sie auf beide Rochaderechte verzichtet. Beide Voraussetzungen sind offen.

## Anwendung nach dem Damentausch

Nach **1. e4 e5 2. Dh5 c5 3. Dxe5+ De7 4. Dxe7+** gibt es drei legale Rückschläge und jeweils dieselben 27 weißen fünften Züge. Wir vergleichen die Antworten, bei denen Schwarz die schlagende Figur im fünften Zug zurückstellt.

| Rückschlag | Schwarzer Rückzug | Bedeutung der 27 Folgestellungen |
|---|---|---|
| 4. … Kxe7 | 5. … Ke8 | Für Schwarz am schwierigsten oder gleich schwer. |
| 4. … Lxe7 | 5. … Lf8 | Beide schwarzen Rochaderechte bleiben bestehen. |
| 4. … Sxe7 | 5. … Sg8 | Für jede weiße Wahl derselbe Spielwert wie in der Läuferreihe. |

Weiß kann mit seinem fünften Zug eigene Rechte verändern. Für denselben weißen Zug bleiben diese Veränderungen in allen drei Reihen gleich. Schwarz steht nach dem Königszug ohne Rochaderecht da.

* **Wenn alle drei Rückschläge mit Rückzug funktionieren sollen**, ist der Nichtverlust in den 27 Königsstellungen notwendig und hinreichend. Das beweist `table_iff`. Ab dem sechsten Zug ist jede Zugwahl frei. Die [frühere Zusammenführung bis Zug sieben](../Damentausch/README.md) erzeugte pro Rückschlag 809 weiße Zugfolgen. Die neue Methode vergleicht den Spielwert früher und erlaubt Schwarz mehr Möglichkeiten.
* **Wenn nur ein Rückschlag funktionieren muss**, reicht ein Nachweis für die 27 Läuferstellungen aus. Das ist `rich_sufficient`. Eine verlorene Läuferstellung würde zunächst nur den Rückzug in diesem Fall widerlegen.
* **Bei völlig freier Wahl** gilt `unrestricted`. Schwarz muss einen Rückschlag wählen, bevor es den fünften weißen Zug kennt. Für jeden weißen Zug, bei dem der Rückzug verliert, muss Schwarz eine andere rettende Antwort besitzen. Der König verwendet die Königsreihe als Referenz, Läufer und Springer verwenden die Läuferreihe.
* **Bei einem erzwungenen weißen Sieg** müsste es mindestens einen gemeinsamen fünften weißen Zug geben, der nach allen drei Rückzügen gewinnt und in der Läufervariante außerdem jede alternative schwarze fünfte Antwort besiegt. Dies folgt aus `common_obstruction`. Die Aussage erlaubt Weiß, gegen abweichende Verteidigungen danach unterschiedlich weiterzuspielen.

### Warum 27 verschiedene Figurenaufstellungen nötig sind

Das Nachspiel sämtlicher legaler schwarzer Antworten im fünften Zug ergibt 589 Folgen nach dem Königsschlag, 671 nach dem Läuferschlag und 590 nach dem Springerschlag. Unter diesen 1.850 Folgen gibt es 1.796 Figurenaufstellungen. 1.769 kommen genau einmal vor. Die übrigen 27 kommen jeweils genau dreimal vor und sind genau die drei Rückzüge nach derselben weißen Wahl.

Wer für jedes der 81 Paare aus Rückschlag und weißem Zug eine schwarze Antwort wählt und ausschließlich über gleiche Figurenaufstellung zusammenfasst, braucht daher mindestens 27 Aufstellungen. Gleichheit ist nur mit den genannten Rückzügen möglich. Diese Zählung betrifft diesen Vergleich im fünften Zug. Andere Beweisverfahren können andere Fallzahlen haben.

## Was offen bleibt

Keiner der 27 unbeschränkten Spielwerte wird hier bestimmt. Auch ein vollständiger Nachweis für den Damentausch ließe frühere Abweichungen offen. Die [Aufgabe zur Grundstellung](https://lefttosolve.com/p/wp-first-move-advantage-in-chess) ist damit weiterhin ungelöst.

## Belege nachprüfen

Die eigenständige Lean-Datei verwendet Lean 4.33.1 und Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. Sie enthält die unveränderten Regeldefinitionen aus der [offiziellen Datei](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/wp-first-move-advantage-in-chess.lean) mit einer kleineren Importliste. Die offene Hauptbehauptung wurde weggelassen. Die benötigten früheren Hilfsbeweise sind enthalten. Die neue Arbeit beginnt im Abschnitt `Corner`. Der Lean-Kernel hat alle im Protokoll aufgeführten Sätze mit den üblichen drei Axiomen oder einer Teilmenge davon geprüft.

In einer entsprechend eingerichteten Lake-Umgebung genügt der erste Befehl. Für den zweiten wird das Python-Paket `chess` benötigt. Getestet wurde mit 2.0.0.

```sh
lake env lean -j2 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true Rochaderecht.lean
python3 Check.py
```

Lean beweist die Übertragung, die Reduktionen einschließlich der Vollständigkeit der 27 Züge und beide Ausgänge der Beispielstellung unter den angegebenen Historienvoraussetzungen. [Check.py](Check.py) prüft unabhängig davon die Erreichbarkeit beider Beispiele aus der Grundstellung, die 9/44-Aufteilung und die Zählung aller 1.850 Fortsetzungen. Das Programm prüft auch, dass in beiden Beispielpartien vor dem 95. Zug keine tote Stellung vorlag. Ohne Reklamation bleibt selbst in der Partie ohne Rochaderecht eine legale Mattfolge möglich, etwa 95. Dh8 Kxg2 96. Dh3#.
