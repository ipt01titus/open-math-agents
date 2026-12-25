# R2.H2 · Schwarz übersteht die fünfte weiße Landung

**Schwarz hat aus der Grundstellung eine Verteidigung, die ein Matt bis einschließlich des fünften weißen Zuges mit Ziel auf den Reihen 5 bis 8 verhindert.** Dabei dürfen alle fünf Landungen Schlagzüge sein. Jeder weiße Zug mit solchem Ziel zählt, auch innerhalb dieser Hälfte. Die Zahl der Zwischenzüge ist durch diese Aussage nicht begrenzt. Bleibt die fünfte Landung aus, reicht der Schutz bis zum Ende der Partie.

Dies ist ein **computergestützter Teilbeweis** zu [R2.H2](https://lefttosolve.com/p/wp-first-move-advantage-in-chess.R2.H2). Lean prüft die Schlussregeln, die Materialgrenze und das Gegenbeispiel zu ihrer Verlängerung. Die vollständige Fallabdeckung beruht auf externen Schachprogrammen. Eine formale Verifikation dieser Programme gegen die Lean-Regeln steht aus. R2.H2 mit Index 11.801 sowie der Spielwert von Schach bleiben offen.

## Der entscheidende Unterschied zwischen zwei Königszügen

Bei der letzten Landung kann Schwarz zwischen zwei legal möglichen Zielen wählen, je nachdem, wo der weiße Läufer steht. Ein Beispiel aus der Suche zeigt, warum diese Wahl wichtig ist. Wir vervollständigen die obere Bretthälfte `4kb1r/1ppQp2p/p2p1p2/4p3` durch einen weißen König auf e1 und die folgenden weißen Läufer. Schwarz ist am Zug und steht durch Dd7 im Schach.

| Weiße Läufer | Alle legalen Antworten von Schwarz |
| --- | --- |
| a4 | Kf7 |
| c4 | Kxd7 |
| a4 und c4 | Keine, Schwarz ist matt |

[Lean](lean/Boundary.lean) und [python-chess](search/check.py) prüfen alle drei Diagramme. Es sind künstliche Ergänzungen einer Teilstellung. Ihre Erreichbarkeit aus der Grundstellung wird nicht vorausgesetzt. Auch ein Königsschlag auf d7 muss als Möglichkeit geprüft werden.

**Fluchtregel.** Betrachte d7 und f7 als mögliche Schritte des schwarzen Königs. Auf keinem der Zielfelder darf eine schwarze Figur stehen. Für jeden Schritt wird die Stellung nach dem Zug einschließlich eines etwaigen Schlags betrachtet. Folgende Bedingungen genügen.

1. Keine weiße Figur auf den Reihen 5 bis 8 greift den König nach dem jeweiligen Zug an.
2. Auf der d-Linie ist nach Kd7 mindestens eines der Felder d5 und d6 besetzt. Entsprechend ist nach Kf7 mindestens eines von f5 und f6 besetzt.
3. Auf den Reihen 1 bis 4 stehen keine weiße Dame und höchstens ein weißer Läufer auf weißen Feldern.

Dann ist mindestens einer der beiden Königszüge legal. Ein äußerer König, Springer oder Bauer erreicht die siebte Reihe nicht direkt. Ein Turm scheitert an der Sperre. Für einen Angriff von außen auf d7 bleiben nur die Läuferfelder a4, g4 und h3, für f7 nur c4, b3 und a2. Alle sind weiß und die Mengen sind disjunkt. Der eine Läufer kann in der gegebenen Stellung nur eine der beiden Antworten verhindern. Das beweist [BlackBishop.dual_exit](lean/Bishop.lean) für die offiziellen Zugregeln.

**Woher kommt die Materialgrenze?** In allen neuen Fällen landet zuerst ein Turm oder Springer. Jeder weiße Bauer benötigt danach noch je eine Landung auf den Reihen 5, 6, 7 und 8 bis zur Umwandlung. Eine neu entstandene Figur steht bei der fünften Landung noch auf Reihe 8. [History.lean](lean/History.lean) beweist dies aus legalen Zugfolgen. Es zeigt auch die Eindeutigkeit des schwarzen Königs, bis zur vierten Landung die der weißen Dame und des weißfeldrigen Läufers sowie für die fünfte die nötige Beschränkung der Außenfiguren. `through_five` setzt voraus, dass die ursprüngliche Dame fehlt, innen verbleibt oder gerade nach innen gezogen ist und beide Königsschritte die lokalen Bedingungen erfüllen.

## Wie die Verteidigung zusammengesetzt wird

Bis zur ersten Landung spielt Schwarz **Sc6, d6, Le6, Sf6, Dd7** und pendelt anschließend mit dem Turm zwischen a8 und c8. Sobald Weiß erstmals landet, darf Schwarz die Fortsetzung anhand der beobachteten Stellung wählen. Das Pendel selbst ist in den [früheren Tests](../ChessBlackFive/search/late.cpp) in beiden Richtungen geprüft. Es sichert auch den Fall ohne jede Landung.

Die neuen Zweige beginnen bei **Txe6** sowie bei **Sxe6 mit schwarzem Turm auf c8** als erster Landung. Schwarz spielt darauf **…fxe6**. Der alte Teilbeweis musste vier Schläge in bestimmten Folgen ausnehmen. Wir ersetzen die Fortsetzung hier bereits ab der ersten Landung. Dadurch entfällt jede Annahme über spätere Schlagziele und die Zahl der Schläge.

| Erste Landung | Bisher ohne Schlagbedingung | Hier ergänzt | Zusammen |
| --- | ---: | ---: | ---: |
| Weißer Zug 2 oder 3 | 1.030 | 0 | 1.030 |
| Weißer Zug 4 | 32.219 | 2 | 32.221 |
| Weißer Zug 5 | 950.553 | 119 | 950.672 |
| Ab Zug 6, Ta8 | 83 | 1 | 84 |
| Ab Zug 6, Tc8 | 82 | 2 | 84 |

Bis zum fünften Zug werden **983.923** konkrete Zugfolgen bis zur ersten Landung gezählt. Ab dem sechsten Zug behandeln wir **168** geometrische Kombinationen aus Turmstellung, Figur und Ziel. Beide Zählweisen sind verschieden. Die späten Fälle umfassen auch Kombinationen, deren Erreichbarkeit nicht eigens nachgewiesen wird.

* [ChessBlackFive](../ChessBlackFive) prüft die Bauern, den zweiten Zug, die Zählung und in beiden späten Turmstellungen 53 ruhige Paare.
* [ChessBlackSix](../ChessBlackSix) ergänzt die [frühen Landungen](../ChessBlackSix/early/EARLY.md), die [übrigen frühen Schläge](../ChessBlackSix/early/CAPTURES.md) und die [späten Fälle](../ChessBlackSix/late/RESERVES.md). Von diesen Resultaten werden nur die Zweige außerhalb der hier neu behandelten Menge benötigt.
* [Die neuen Programme](search) schließen die übrigen 121 frühen und drei späten Fälle. [Das Protokoll](logs/e6.log) weist alle fünf Läufe getrennt aus.

[BlackGate.first_split](lean/Gate.lean) beweist die allgemeine Aufteilung beim ersten gezählten Zug. Bei gemeinsamer Eröffnung dürfen die beiden Klassen verschiedene Fortsetzungen verwenden. [BlackGate.combine](lean/Gate.lean) liefert unter diesen Voraussetzungen `BlackFour.Landings 5` und daraus `BlackFour.Region 13`. Auch nach der letzten Landung wird noch auf Matt geprüft. Die konkreten Voraussetzungen aus den Schachläufen werden in Lean nicht als Axiome vorausgesetzt.

## Die Grenze vor der sechsten Landung

Die [Beispielpartie](search/boundary.pgn) beginnt mit 1. h4 Sc6 2. Th3 d6 3. Te3 Le6 4. Txe6 fxe6 5. h5 g6 6. hxg6 Dd7 7. g7 Sf6 8. g8=L e5 9. Lc4.

Der Umwandlungszug ist Landung fünf. Der Rückzug nach c4 kostet keine Landung. Jetzt stehen zwei weißfeldrige Läufer auf c4 und f1. [BlackBishop.Examples.boundary](lean/Boundary.lean) widerlegt damit die Behauptung, die Materialgrenze bleibe allein wegen des Zählerstands fünf bis unmittelbar vor der sechsten Landung erhalten. [Live.lean](lean/Live.lean) prüft mit der möglichen Fortsetzung 9…Dg4 10. f3 Dg3# auch die Partiegeschichte einschließlich Remisregeln. Schwarz ist zu dieser Fortsetzung nicht gezwungen. Die Partie ist kein Gegenbeispiel zur Verteidigung durch sechs Landungen.

Für eine sechste Landung sollte die Suche die Art und den späteren Verbleib der umgewandelten Figur speichern. Auch die mögliche Rückkehr einer zusätzlichen Dame ist dann zu berücksichtigen. Außerdem müsste jede bisher nur auf Mattfreiheit geprüfte fünfte Landung eine tragfähige Fortsetzung erhalten.

## Nachprüfen

Die [Beschreibung der Schachprüfung](SEARCH.md) erläutert die Abstraktion, die Sonderzüge und den unabhängigen Nachtest. Benötigt werden die benachbarten Verzeichnisse desselben Forschungszweigs. Wie in [ChessReset118](../ChessReset118) werden Lean und Mathlib 4.33.1 mit eingerichtetem Suchpfad verwendet. Für die Schachprüfung genügen GNU C++17 und Python 3 mit `chess==1.11.2`.

```bash
sha256sum -c SHA256SUMS
bash verify.sh
bash replay.sh --with-base
```

`bash replay.sh` allein wiederholt die neuen Fälle und beide Python-Prüfungen. Mit `--with-base` laufen zusätzlich die benötigten früheren Testgruppen. `bash verify.sh --built` setzt die bereits kompilierten Vorgängermodule bis einschließlich `FifthSplit` im Lean-Pfad voraus. Die fünf neuen Lean-Dateien liefern [17 Axiomberichte](logs) mit ausschließlich `propext`, `Classical.choice` und `Quot.sound`. Das offene Haupttheorem der upstream-Datei wird nicht verwendet.
