# Was die 400 ersten Zugpaare über perfektes Schach aussagen

Der Spielwert der normalen Schachgrundstellung bleibt offen. Der neue Beweis gibt ein Kriterium dafür, wann schon eine einzige Zahl einen Schwarzsieg beweisen oder ausschließen würde. Sei **H** die Zahl der Zugpaare aus erstem weißem und erstem schwarzem Zug, nach denen Weiß gegen jede schwarze Fortsetzung mindestens Remis sichern kann. Für H zählt der Wert im vollständigen Schachspiel. Es gibt 20 × 20 = 400 solche Zugpaare.

| Tatsächlicher Wert von H | Folgerung für perfektes Spiel ab der Grundstellung |
|---|---|
| 0 bis 95 | Durch die bewiesenen Eröffnungsbeziehungen ausgeschlossen |
| 96 bis 103 | Schwarz hat eine Gewinnstrategie |
| 104 bis 380 | Die untersuchten Bedingungen lassen bei jeder einzelnen Zahl alle drei Ergebnisse zu |
| 381 bis 400 | Weiß kann mindestens Remis sichern. Bei jeder einzelnen Zahl bleiben in den Modellen Remis und Weißsieg möglich |

Die untere Schranke von 96 war aus der bisherigen Projektarbeit bekannt. Der tatsächliche Wert von H wurde bisher nicht bestimmt. Die 879 rechnerisch geprüften Kombinationen von H und Spielausgang zeigen, wo die erfassten Bedingungen eine Aussage zulassen.

## Warum sich die Art des ersten weißen Zuges auswirkt

Ein weißer Erstzug, der mindestens Remis garantiert, muss gegen alle 20 schwarzen Antworten halten. Darüber hinaus erzwingen Farbtausch und der Unterschied zwischen einem Bauern-Doppelschritt und zwei Einzelschritten weitere haltbare Stellungen. Für jedes der 160 bereits bewiesenen Paare von Eröffnungen ist die Summe der beiden weißen Spielwerte mindestens einen ganzen Punkt (zwei Halbpunkte). Mindestens eine der zwei Stellungen ist also für Weiß haltbar. Die neuen Beweise wählen solche Paare aus, dass sie weder die 20 vorgegebenen Zellen noch einander überschneiden.

| Erster weißer Zug mit Nichtverlustgarantie | Zusätzlich erzwungene haltbare Zellen | H insgesamt mindestens |
|---|---:|---:|
| Ein Bauern-Einzelschritt, etwa e3 | 84 | **104** |
| Ein Springerzug, etwa Sf3 | 88 | **108** |
| Ein Bauern-Doppelschritt, etwa e4 | 96 | **116** |

Lean bestätigt jede der 20 Zeilen einzeln. Für einen Schwarzsieg braucht Schwarz gegen jeden weißen Erstzug mindestens eine gewinnende Antwort. Diese 20 verschiedenen Zellen können nicht zu H zählen. So ergibt sich die Obergrenze von 380 bei einem Schwarzsieg. In den endlichen Modellrechnungen kann jeder der 20 Erstzüge der einzige weiße Gewinnzug sein. Für jeden kann er auch der einzige Zug sein, der ein Remis hält. Damit lässt sich aus den geprüften Daten kein einziger Erstzug als Kandidat für perfektes Spiel streichen.

## Welche schwarzen Antwortpläne ausscheiden

Ein Antwortplan legt für jeden der 20 weißen Erstzüge einen schwarzen Erstzug fest. Für die Rechnung heißen spiegelbildliche Züge beider Farben gleich. Schreibt man die Antwortfunktion als π, den Bauern-Einzelschritt auf Linie f als s(f) und den Doppelschritt als d(f), gilt für jeden schwarzen Gewinnplan und jede der acht Linien

```text
π(π(s(f))) ≠ d(f).
```

Die doppelte Anwendung vergleicht zwei mögliche Eröffnungen. Beispielsweise scheidet ein Plan aus, der auf 1. d3 mit … Sf6 und auf 1. Sf3 mit … d5 antwortet. Von diesen beiden erreichten Stellungen kann Weiß mindestens eine halten. Ein stets gleicher schwarzer Doppelschritt scheitert an diesem Test auf seiner eigenen Linie.

Für die 160 Paarungleichungen ist der Test vollständig. Besteht π ihn, erfüllt eine abstrakte Tabelle die Ungleichungen, in der alle gewählten schwarzen Antworten gewinnen. Dazu gibt man genau den gewählten Zellen den weißen Wert null und allen übrigen den Wert zwei. Im vollständigen Spiel liefert dieser Test eine notwendige Bedingung. Über die tatsächliche Stärke eines Plans, der ihn besteht, entscheidet das Weiterspiel.

Von den 20²⁰ möglichen Antwortplänen schließt der Test **34.019.782.095.276.840.448.000.000** aus, rund **32,44 Prozent**. Gezählt werden Funktionen, die genau einen ersten schwarzen Zug je weißem Erstzug benennen. Über die Gewinnwahrscheinlichkeit von Schwarz sagt dieser Anteil nichts aus.

## Wie die Anzahl berechnet wurde

Für k fest gewählte Linien sei F(k) die Anzahl der Funktionen, welche die verbotene Gleichheit auf allen diesen Linien erfüllen. Die k Zwischenwerte π(sᵢ) sind verschieden, weil die Endwerte dᵢ verschieden sind. Ist ein Zwischenwert zugleich ein ausgewählter Startwert sⱼ, so ist π(sⱼ) bereits als dᵢ festgelegt. Diese Überlappungen bilden t disjunkte gerichtete Paare unter den k Linien. Mit (x)ᵣ als fallender Fakultät gilt

```text
F(k) = Summe über t = 0,…,⌊k/2⌋ von
       (k)₂ₜ / t! · (20−k−t)ₖ₋₂ₜ · 20^(20−2k+t).
```

Der erste Faktor wählt die gerichteten Paare. Der zweite besetzt die übrigen Zwischenwerte. Der dritte zählt alle Entscheidungen an noch freien Eingaben. Inklusion und Exklusion über die acht Linien ergibt die Anzahl der Pläne ohne Treffer. Ein zweiter Algorithmus summiert über die tatsächlichen Mengen von Zwischenwerten. Beide werden zusätzlich für kleinere Spielzeuggrößen gegen vollständige Aufzählungen geprüft.

## Prüfungen

Die fünf neuen Lean-Module von `ChessPolicyObstruction` bis `ChessPolicyFirstMove` beziehen ihre Aussagen auf die offizielle Schachdefinition. Die Axiomprotokolle liegen bei. Die Modellrechnung spielt 206.604 Zugfolgen einschließlich Zwischenknoten nach. Dazu gehören sämtliche 197.281 legalen Vier-Halbzug-Folgen. Sie prüft alle legalen Minimax-Übergänge bis zur Suchgrenze, Zugumstellungen, Farbtausch, 160 Paarungleichungen, 969 Vergleiche über gespiegelte Fortsetzungen, 23.159 Uhrvergleiche sowie die erzwungenen Mattvarianten. Hypothetisch belegt werden die noch offenen Fortsetzungen. Eine erfüllende Belegung ist kein Beweis dafür, dass die betreffende Fortsetzung im vollständigen Schachspiel tatsächlich diesen Wert hat.

## Welche frühen Mattzwänge feststehen

Zwei unabhängige Suchprogramme wurden für beide Farben auf jede legale Zugfolge nach drei und nach vier Halbzügen angesetzt. Als Tiefe zählen weitere eigene Züge der mattsetzenden Seite. Bereits beendete Partien zählen mit Tiefe null. Die Zählung erfolgt nach Zugfolgen, sodass zwei Zugfolgen zur selben Stellung getrennt zählen.

| Ausgangspunkt der Suche | Geprüfte Zugfolgen | Suchgrenze je Farbe | Erzwungene Mattgewinne |
|---|---:|---:|---|
| Nach dem zweiten weißen Zug | 8.902 | 5 weitere eigene Züge | 16 für Schwarz, davon 8 in einem und 8 in zwei Zügen |
| Nach dem zweiten schwarzen Zug | 197.281 | 4 weitere eigene Züge | 675 für Weiß, 16 für Schwarz |

Von den 675 weißen Gewinnen nach vier Halbzügen brauchen 347 einen, 303 zwei und 25 drei weitere weiße Züge. Bei acht schwarzen Gewinnen steht Weiß bereits matt, bei weiteren acht kann Schwarz in einem weiteren eigenen Zug mattsetzen. Zusätzlich wurden für Weiß 908 Vier-Halbzug-Folgen bis zum fünften eigenen Zug geprüft, in denen die Entwicklung des weißen e-Bauern und des Läufers oder der Dame auf einen gezogenen schwarzen König oder einen gezogenen f-Bauern trifft. Alle 125 dort gefundenen Mattgewinne waren bereits in der kürzeren Suche enthalten. Außerhalb dieser Horizonte bleibt die Bewertung der übrigen Zugfolgen offen.

Alle 984 Modellbelegungen erfüllen auch diese konkreten Mattbefunde. Für jede der 879 einzeln untersuchten Kombinationen aus Anzahl und Ausgang gibt es eine geprüfte Belegung. Die übrigen 105 Belegungen prüfen unter anderem einzelne weiße Erstzüge und feste schwarze Antworten. Der Nachweis einer Gewinnstrategie in einer frühen Stellung gilt für den ganzen weiteren Spielverlauf. Ob diese Stellung gegen die beste Verteidigung schon aus der Grundstellung erzwungen werden kann, ist eine eigene Frage.

## Nachrechnen

Das ZIP enthält die Lean-Quellen mit ihren Forschungsabhängigkeiten, die Modellbelegungen, Eingaben und Prüfprotokolle. Die folgenden Aufrufe sind für das entpackte Archiv gedacht. Die Python-Referenzimplementierung verwendet das Paket `chess==1.11.2`. CaDiCaL wird nur beim Erzeugen neuer Belegungen benötigt.

```sh
python3 CountPolicies.py
python3 RowBounds.py
python3 VerifyModels.py inputs models
python3 BuildModels.py inputs neue-modelle /pfad/zu/cadical
python3 VerifyModels.py inputs neue-modelle
python3 RebuildLean.py /pfad/zu/formal-conjectures /pfad/zu/leeren-oleans
```

Für Lean wird das vorbereitete Left-to-Solve-Projekt mit Mathlib und der offiziellen Schachdefinition vorausgesetzt. Der Prüflauf verwendete Lean 4.33.1 und formal-conjectures-Revision `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. Die Axiomlisten der neuen Lehrsätze führen ausschließlich `propext`, `Classical.choice` und `Quot.sound` auf.

Die vollständigen zeitlich begrenzten Mattsuchen lassen sich mit den beiden Programmen `Probe` und `ProbeIndependent` wiederholen. Ihre Quelltexte und Bauanleitungen liegen in den zuvor veröffentlichten Belegpaketen. Beide berücksichtigen bei jedem Verteidigungszug sämtliche legalen Möglichkeiten, soweit das Minimax-Ergebnis sie erfordert. Bei gefundenen Gewinnen prüft python-chess die Varianten erneut unter Berücksichtigung der Remisregeln.

```sh
python3 MateCensus.py /pfad/zu/ordering 5 drei --plies 3
python3 MateCensus.py /pfad/zu/ordering 4 vier --plies 4
python3 MateCensus.py /pfad/zu/ordering 5 auswahl --plies 4 --exposed
```

[Offizielle Aufgabe](https://lefttosolve.com/p/wp-first-move-advantage-in-chess/agent.txt) · [Vorherige Forschungsberichte und Quellen der Suchprogramme](https://github.com/ipt01titus/open-math-agents/tree/d671e8549135c0a83debc83f54849524db982a1c/research/ChessG5Frontier)
