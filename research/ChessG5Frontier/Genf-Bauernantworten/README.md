# Halten …c5 oder …g5 gegen alle 29 zweiten Züge nach 1. e4 e5?

**Die Frage bleibt für beide Bauernzüge offen.** Für zwei konkrete Angriffe lässt sich jetzt genau angeben, welche schwarzen Antworten einen erzwungenen Verlust überhaupt noch vermeiden können. Diese Eingrenzungen sind in Lean mit der wirklichen Zugvorgeschichte, den Remisregeln und ohne Begrenzung der anschließenden Partie bewiesen.

| Weißer Angriff | Alle legalen schwarzen Antworten | Für mindestens Remis verbleiben |
|---|---:|---|
| 2. Dh5 c5 3. Dxe5+ | 3 | 3. … De7, Le7, Se7 |
| 2. Lc4 g5 3. Dh5 | 25 | 3. … De7, Df6, Sh6, d5 |

Nach 2. Lc4 g5 3. Dh5 erlauben 20 Antworten sofort 4. Dxf7#. Auf 3. … Ke7 erzwingt Weiß 4. Dxf7+ Kd6 5. Dd5+ Ke7 6. Dxe5#. Die beiden schwarzen Königszüge sind jeweils erzwungen. Für die vier übrigen Antworten schließt die vollständige Suche ein von Weiß erzwingbares Matt in den folgenden fünf weißen Zügen aus.

Die Sätze «safeC» und «safeG» besagen für die jeweilige Tabellenstellung eine Äquivalenz. Schwarz hält mindestens remis genau dann, wenn mindestens eine der aufgeführten Fortsetzungen hält. «uniformC» und «uniformG» zeigen, dass eine für alle 29 weißen Möglichkeiten ausreichende Verteidigung auch die jeweilige Tabellenprüfung bestehen muss. Um einen der beiden festen Bauernzüge zu widerlegen, würde es deshalb genügen, alle drei beziehungsweise vier verbliebenen Stellungen der zugehörigen Zeile als Weißgewinn zu beweisen. Eine einzelne haltbare Stellung in der Tabelle deckt nur diesen weißen Angriff ab.

## Alle 29 weißen Züge

Zwei unabhängige Mattsuchen fanden nach keinem der 29 weißen Züge und keiner der beiden festen schwarzen Antworten ein von Weiß erzwingbares Matt in den nächsten sechs weißen Zügen. Das umfasst die weißen Züge 3 bis einschließlich 8. Bei 54 Stellungen liefen beide Suchen direkt ab der Ausgangsstellung. Für die vier zeitaufwendigsten Stellungen wurde jeder legale dritte Zug von Weiß separat erfasst. Für jeden dieser insgesamt 142 Züge ist eine legale schwarze Antwort mit überprüftem Fünf-Züge-Ergebnis gespeichert. Dies belegt die zeitlich begrenzte Aussage. Ein späterer erzwungener Gewinn bleibt möglich.

[Alle 29 Fälle im Vergleich](29-Faelle.csv) · [Mattsuche für vier aufgeteilte Stellungen](split-six.jsonl) · [Geprüfte Fortsetzungen nach fünf weißen Angriffen](replies.jsonl)

## Wo die Suche nach einem Gegenbeispiel ansetzen kann

2. d4 erhielt gegen beide Bauernzüge in der vertieften Auswahl die günstigste Bewertung für Weiß. Stockfish 18 Lite bewertet 2. … c5 3. dxe5 mit +2,10 und 2. … g5 3. Sf3 mit +2,21, jeweils aus weißer Sicht nach rund 24 Millionen Knoten ab der Stellung nach dem zweiten schwarzen Zug. Alle 58 Stellungen wurden zunächst mit 350.000 Knoten je Stellung bewertet. Die vier bestbewerteten pro Verteidigung wurden mit 4 Millionen Knoten und davon die drei besten mit 24 Millionen nochmals untersucht. Enginebewertungen ordnen die Suche. Sie bestimmen keinen spieltheoretischen Wert.

Nach dem Läuferangriff 2. Lc4 g5 3. Dh5 und der Antwort 3. … De7 liegt die separate Schätzung bei +0,60 aus weißer Sicht (14 Millionen Knoten). Die große Zahl sofort verlierender schwarzer Antworten lässt für sich genommen keinen Schluss darauf zu, ob Schwarz bei bestem Spiel verliert.

## Prüfung und Quellen

Die Ergebnisse der 21 einzelnen Mattnachweise und die beiden Äquivalenzen samt Folgerungen wurden lokal im Lean-Kernel gegen die offiziellen Schachdefinitionen geprüft. Die Axiomenausgabe nennt ausschließlich propext, Classical.choice und Quot.sound. Der Ausgang nach 1. e4 e5 und der Ausgang aus der normalen Grundstellung bleiben offen. Der Modellkontingentverbrauch wurde nicht ausgewiesen.

[Offizielle Aufgabenstellung](https://lefttosolve.com/p/wp-first-move-advantage-in-chess) · [Prüfung wiederholen](Reproduzieren.md) · [Lean-Prüfprotokoll](Lean-Pruefung.txt)
