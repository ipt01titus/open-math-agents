# Was ein zweiter Besuch der Grundstellung über den ersten verrät

**Der Spielwert der normalen Schachgrundstellung bleibt offen.** Wir können jetzt eine Aussage über alle 16 Bauernanfänge auf eine einzige, legal erreichte Stellung übertragen. Außerdem lassen sich im untersuchten Damentausch konkrete taktische Fehler beheben. Die beiden Ergebnisse haben unterschiedliche Reichweiten.

## Ein exakter Test für die 16 Bauernanfänge

Die [Springerpartie zum Nachspielen](Springer-Rueckkehr.pgn) führt mit ausschließlich legalen Springerzügen in 50 vollen Zügen zum ersten Mal zur Ausgangsstellung zurück. Weiß ist am Zug. Alle vier Rochaderechte bestehen noch. Der Halbzugzähler steht auf 100. Kein vorzeitiges Partieende ist eingetreten. Die PGN endet mit einem Stern, weil Weiß noch keine Entscheidung getroffen hat.

**Weiß kann hier genau dann einen Sieg erzwingen, wenn in der normalen Grundstellung mindestens einer der 16 ersten Bauernzüge einen Sieg erzwingt.**

* Weiß kann sofort wegen der 50-Züge-Regel Remis beanspruchen. Schwarz hat daher keinen erzwungenen Sieg.
* Beginnt Weiß jetzt mit einem Springerzug, kann Schwarz sofort Remis beanspruchen. Wer für Weiß einen Sieg garantieren will, muss einen Bauern ziehen.
* Ein Bauernzug setzt den Halbzugzähler zurück. Frühere Stellungen aus der Springerpartie können danach nicht erneut entstehen. Die Gewinnfrage nach diesem Bauernzug ist dieselbe wie nach dem entsprechenden ersten Zug einer neuen Partie.

Die nützliche Folgerung ist einseitig. Ein Beweis, dass Schwarz bei der Rückkehr eine Niederlage vermeiden kann, würde **alle 16 Bauernanfänge als erzwungene weiße Siege ausschließen**. Dass Weiß selbst Remis beanspruchen kann, reicht dafür nicht. Auch der Wert dieser Rückkehrstellung ist noch unbekannt. Für Weiß bleiben dort nur Sieg oder Remis möglich.

Der Satz [exactDraw](ClockRootTest.lean) nennt drei zusammen notwendige und hinreichende Bedingungen für ein Remis aus der normalen Grundstellung.

1. Bei der Rückkehr nach 50 vollen Zügen können beide Seiten eine Niederlage verhindern.
2. Keiner der vier anfänglichen Springerzüge erzwingt einen weißen Sieg.
3. Falls alle 16 Bauernanfänge für Weiß verlieren, erlaubt wenigstens ein Springeranfang Weiß, gegen jede der 20 schwarzen Antworten eine Niederlage zu vermeiden.

[ClockRows.lean](ClockRows.lean) prüft die Öffnungszüge und die Zähler. [ClockSplit.lean](ClockSplit.lean) untersucht zusätzlich abstrakte Zählerstände. [Excursion.lean](Excursion.lean) und [LiveTour.lean](LiveTour.lean) belegen den konkreten Weg und die Anwendbarkeit der Regeln. Der Satz `lateReturn` umfasst jede noch laufende legale Rückkehr mit derselben Brettstellung und mindestens 98 Halbzügen. Die Berechnungen mit hypothetischen Zählern 97 und 98 setzen keine Erreichbarkeit dieser Zählerstände voraus.

## Ein taktischer Fehler in der früheren Tabelle

Ausgangspunkt ist **1. e4 e5 2. Dh5 c5 3. Dxe5+ De7 4. Dxe7+**. Die [frühere Tabelle](../Zugfolgen-402/Positions.csv) untersuchte die Antwort 4…Lxe7. In Nr. 212 folgt **5. La6 Sc6 6. Lxb7**.

* Nach **6…Sf6? 7. Lxa8** bleibt Weiß selbst nach der materiell besten Antwort 7…Sxe4 mit sechs Punkten im Vorteil.
* Nach **6…Lxb7** hat Schwarz bei optimalem Spiel für den unten definierten kurzen Test nach Zug sieben einen Punkt mehr.

Der frühere Übertragungsbeweis behält seine Gültigkeit. Er setzt Nichtverlust voraus und entscheidet die Spielwerte der Tabellenzeilen nicht. Der Befund betrifft die Wahl der Verteidigung.

### Was genau berechnet wurde

Der Test endet nach dem siebten schwarzen Zug. Weiß maximiert, Schwarz minimiert die Materialdifferenz Weiß minus Schwarz. Ein Bauer zählt 1, Springer und Läufer jeweils 3, ein Turm 5 und die Dame 9. Vorzeitiges Matt hat mit +100 oder −100 Vorrang, Patt zählt 0. Die Werte entscheiden keinen späteren Spielverlauf. Beispielhaft zeigt [Examples.txt](Examples.txt), warum sofortiges Matt Vorrang haben muss. Nach 4…Lxe7 5. f4 d5 6. g4 Lxg4 verliert 7. exd5? durch Lh4#. Der einzige im Test optimale Zug ist 7. Lb5+ mit Wert 0.

Für jede der 1.208.410 legalen Zugfolgen bis einschließlich Schwarz 6 berechnet [Seven.cpp](Seven.cpp) die beste weiße Fortsetzung gegen die beste schwarze Antwort. [AuditSeven.cpp](AuditSeven.cpp) prüft unabhängig die vollständige Menge legaler Züge und alle Werte mit der Zugerzeugung von Stockfish. Die zweite Rechnung erfasste 33.733.221 weiße siebte Züge und 839.925.205 schwarze Antworten. [Prüfprotokoll](AuditSeven.txt)

| Rückschlag | Zugfolgen bis Schwarz 6 | Testwert bei freier Zugwahl bis Schwarz 7 | Frühestes mögliches weißes Matt |
|---|---:|---:|---|
| 4…Lxe7 | 466.348 | 0 | Zug 8 |
| 4…Sxe7 | 375.870 | +1 | Zug 7 |
| 4…Kxe7 | 366.192 | +1 | Zug 7 |

Unter dieser Bewertung kann **nur 4…Lxe7** den weißen Materialvorsprung bis zum Ende von Zug sieben gegen jede weiße Wahl ausgleichen. Eine konkrete Strategie spielt auf 5. b3, c3, Sa3, Sc3 oder Lb5 jeweils **Sf6**, sonst **Sc6**. [Ausgleich.csv](Ausgleich.csv) gibt für alle 744 damit verbundenen Zugpaare die konkrete sechste Antwort an. Ein einziger schwarzer Zug als pauschale Antwort im fünften Zug genügt nicht. Genau drei Zweiermengen genügen bei passender Zuordnung. Es sind Sc6 und jeweils einer der Züge Sf6, Lf6 oder Lh4. Die beiden Läuferzüge werden nur eingesetzt, wo sie legal und für die Schranke ausreichend sind.

### Was sich bei Beibehaltung der bisherigen fünften Antworten ändern lässt

Hier bleibt der [bisherige Plan für Zug fünf](../Zugfolgen-402/README.md) fest. Die [Gegenüberstellung aller 692 Zugpaare](Antworten.csv) enthält sowohl den alten Zug als auch zwei geprüfte Alternativen. Die Dateien verwenden die internationale Kurznotation mit N für Springer, B für Läufer und R für Turm.

| Verteidigung | Prüfstellungen | Geänderte sechste Antworten | Höchster weißer Testwert | Fälle mit mindestens +3 |
|---|---:|---:|---:|---:|
| Bisher | 402 | 0 | +6 | 46 |
| Reparatur mit gleicher Größe | 402 | 46 | +2 | 0 |
| Kleinster Plan mit höchstens +1 | 417 | 78 | +1 | 0 |

Die Grenze von 417 ist für die direkte Übertragung bei gleicher Figurenaufstellung nach Zug sechs scharf. [Disjoint417.txt](Disjoint417.txt) enthält 417 weiße Zugpaare. Für diese Paare führen alle 10.412 Antwortmöglichkeiten mit Testwert höchstens +1 zu paarweise getrennten Mengen von Figurenaufstellungen. Weniger Prüfstellungen reichen daher für dieses Verfahren nicht. Die 417er-Tabelle erreicht die Schranke. Bei der Auswahl der sechsten Antworten kann Schwarz bei 13 der 692 Zugpaare selbst im besten Fall den Wert +1 nicht unterschreiten. Für einen garantierten Ausgleich im Test müssen bereits fünfte Antworten geändert werden.

Die Untergrenzen und die Materialwerte stammen aus erschöpfenden Rechnungen außerhalb von Lean. Lean belegt für beide neuen Tabellen die **bedingte Übertragung für das ganze Spiel**. Ein Nachweis, dass Schwarz in allen Prüfstellungen einer Tabelle mindestens Remis halten kann, würde diese Garantie auf die Stellung nach 4. Dxe7+ übertragen. Die Voraussetzungen sind offen. [Beweis für 402](Claim402.lean) · [Beweis für 417](Proof417.lean)

## Mattmöglichkeit und Mattzwang

Bei Mithilfe des Gegners führen nach König oder Springer als Rückschlag sieben verschiedene Zugfolgen bis Schwarz 6 zu sechs Figurenaufstellungen mit insgesamt neun weißen Mattfortsetzungen. Nach dem Läuferrückschlag ist bis einschließlich Weiß 7 kein weißes Matt möglich. Ein Beispiel für Zug acht ist **4…Lxe7 5. Sc3 Kd8 6. e5 Kc7 7. Lb5 Ld8 8. Sd5#**.

Die Einzelfälle einschließlich der vorangehenden legalen Partie prüft Lean in [MatesSeven.lean](MatesSeven.lean) und [MateEight.lean](MateEight.lean). Die Vollständigkeit der Suche über die übrigen Zugfolgen stammt aus der unabhängigen Aufzählung. [Matt im siebten Zug](Mattvarianten.pgn) · [Matt nach dem Läuferrückschlag](Laeufer-Matt.pgn)

Zwei unabhängige Mattsuchen schließen einen **erzwungenen** weißen Mattgewinn bis einschließlich Zug zehn nach jeder der 1.850 legalen Folgen bis Schwarz 5 aus. Nach den beiden reparierten Plänen bis Schwarz 6 und dem Ausgleichsplan reicht der Ausschluss bis einschließlich Zug zwölf. Die Mattsuche lässt Schwarz ab dem jeweiligen Testbeginn frei verteidigen. Sie kann daher für Zug sieben eine andere Antwort wählen als der Materialtest. Für den Mattangriff werden Remisreklamationen ignoriert und Zähler vereinheitlicht. Ein späterer Gewinn bleibt möglich. [Suchprotokoll](Search.txt)

## Nachprüfung

Die [vorhandene Anleitung](../Reproduzieren.md) beschreibt das Projekt FORMAL und das entpackte Verzeichnis BELEGE. Verwendet wurden Lean 4.33.1, formal-conjectures 9097e2f90e66, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474 und python-chess mit chess 1.11.2. Die Schachprogramme verwenden die im bisherigen Paket enthaltenen Zuggeneratoren. Aus diesem Ordner laufen die folgenden Prüfungen.

```sh
sh BuildLean.sh "$FORMAL"
python3 "$BELEGE/BuildEngines.py"
sh Recheck.sh "$BELEGE" --engines "$BELEGE/bin" --jobs 4
```

Ohne die Option `--engines` entfallen die begrenzten Mattsuchen. Der Wiederholungslauf prüft weiterhin die beiden Berechnungen der Materialwerte, die Tabellen, die Schachpartie mit 100 Halbzügen und die Untergrenzen. [Lean-Axiomprotokoll](Lean-Pruefung.txt) · [Offizielle Aufgabe](https://lefttosolve.com/p/wp-first-move-advantage-in-chess/)
