# Was zwei schwarze Bauernzüge über perfektes Schach verraten

**Der Ausgang bei perfektem Spiel aus der Grundstellung ist offen.** Für die feste Eröffnung **1…g5 und 2…c6** liefert dieser Lauf eine überprüfbare hinreichende Bedingung für ein Remis. Es bleiben 267 ausdrücklich angegebene Stellungen mit Weiß am Zug. Könnte Schwarz in jeder von ihnen bis zum Ende mindestens Remis halten, wäre der Remisbeweis für die Grundstellung vollständig. Ein erzwungener Weißsieg in einer dieser Stellungen würde genau diesen Ansatz widerlegen. Andere Eröffnungsstrategien blieben möglich.

Für 64 disjunkte Eröffnungspaare ist bereits bewiesen, dass Schwarz jeweils mindestens eine der beiden Stellungen bis zum Partieende halten kann. Die Farbsymmetrie hinter diesem Ergebnis ist im Zusatzbericht am Beispiel der Skandinavischen Verteidigung erklärt. [64 Eröffnungspaare](./Gespiegelte-Eroeffnungen.md) · [Was ein Sieg aus der Grundstellung voraussetzt](./Entscheidungsbedingung.md)

## Die 267 Stellungen

Nach 1…g5 gibt es über alle weißen Erstzüge hinweg 444 legale Zugfolgen bis zum zweiten weißen Zug. Schwarz kann in jedem Fall 2…c6 spielen. Zugumstellungen führen zu 267 verschiedenen Stellungen. In jedem Fall steht der Halbzugzähler wieder auf null. Die vorausgegangenen Stellungen können nach dem Bauernzug für spätere Remisansprüche weggelassen werden. Das ergibt eine gemeinsame, exakt bestimmte Beweisaufgabe für Zugfolgen, die auf dasselbe Brett führen. Die vollständigen Rochade- und En-passant-Rechte gehören zum Vergleich.

Der Lean-Kernel prüft in 20 Teilbeweisen für jeden weißen Erstzug alle legalen zweiten weißen Züge, die Antwort …c6 und den Verweis auf die jeweilige Stellung. Der Satz `ChessG5Frontier.sufficient` verbindet die 267 Verteidigungen unmittelbar mit dem Remisziel von Left to Solve. Die Garantie für Weiß folgt aus der bereits geprüften Zugfolge 1.g3 und 2.g4 sowie einem Farbtausch. Der Nachweis deckt alle 20 schwarzen Erstzüge gegen 1.g3 ab. Der Kernel hat außerdem für alle 267 externen Suchstellungen sämtliche 64 Felder, Zugrecht, Rochaderechte, En-passant-Feld und Halbzugzähler mit der Beweistabelle abgeglichen. Die 267 Verteidigungen bis zum Partieende sind offen. Die direkte Berechnung dieser neuen Bedingung endete bei einem Limit von 65.000 Heartbeats.

Die Zahl 267 ist bei festem 1…g5 die kleinste mögliche Zahl verschiedener Stellungen, wenn Schwarz im zweiten Zug einen Bauernzug oder einen Schlagzug wählen und jeder der 444 Verläufe durch eine erreichte Stellung abgedeckt werden soll. Der Kontrolllauf zählt alle 3.996 erreichbaren Stellungen nach einem solchen Zug. Er benennt 267 weiße Zugfolgen, von denen keine zwei auf dieselbe Zielstellung kommen können. Die Strategie 2…c6 erreicht die damit vorgegebene Untergrenze.

| Erster schwarzer Doppelschritt | Legale Zugfolgen bis Weiß 2 | Kleinste Anzahl verschiedener Zielstellungen |
|---|---:|---:|
| …a5 | 445 | 268 |
| …b5 | 444 | 267 |
| …c5, …d5, …e5 oder …f5 | je 446 | je 269 |
| …g5 | 444 | 267 |
| …h5 | 445 | 268 |

Die Minimalitätsaussage betrifft das Zählen von Zielstellungen in dieser festgelegten Klasse von Eröffnungsplänen. Ein anderer Beweis könnte mehrere Stellungen gemeinsam behandeln, eine andere schwarze Antwort wählen oder eine Variante schon früher abschließen.

## Wie weit die Verteidigung heute reicht

In sämtlichen 267 Stellungen haben zwei unabhängige, vollständige Mattsuchen ein erzwungenes weißes Matt in den nächsten sechs weißen Zügen ausgeschlossen. Schwarz kann sich also trotz der im Voraus festgelegten Züge …g5 und …c6 **mindestens bis einschließlich des achten weißen Zuges** gegen ein Matt verteidigen. Durch die geprüfte Farbspiegelung gibt es auch für Weiß eine entsprechend lange Verteidigung mit 1.g3 und 2.g4.

Die Mattsuche umfasst darüber hinaus alle 897 Eröffnungsverläufe, in denen …g6 im zweiten schwarzen Zug illegal ist. In jedem dieser Fälle ermöglichen **beide** Ausweichzüge, …c6 und …Sc6 von b8, die Verteidigung bis einschließlich des achten weißen Zuges. Unter Berücksichtigung aller Zugumstellungen haben die Programme dafür 1.198 verschiedene Stellungen geprüft und in jeder übereingestimmt. Für die übrigen 8.005 Eröffnungsverläufe mit legalem …g6 gilt weiterhin die geprüfte allgemeine Grenze bis zum siebten weißen Zug. Für einen anderen, mit 1…e5 beginnenden Plan war zuvor bereits eine Verteidigung bis zum neunten gegnerischen Zug bekannt.

## Wiederhergestellte Prüfungen

Das Archiv enthält die Lean-Quellen zu den elf erzwungenen Weißsiegen nach 1.e3 f6 2.Ld3 und die genauen acht übrigen schwarzen Antworten. Ebenfalls enthalten sind die Protokolle, der vollständige frühere Beweisversuch für die Grundstellung und das Urteil des offiziellen lokalen Prüfers. Die abschließende Berechnung dieses Versuchs erreichte das Limit von 130.000 Heartbeats. Der Prüfer hat den Beweis abgelehnt. Die allgemeine Klassifikation der beiden überall legalen Antwortpaare ist extern vollständig ausgezählt. Die archivierten Lean-Nachweise zu dieser allgemeinen Klassifikation setzen die entsprechende endliche Tabellenprüfung voraus. Die konkrete Untersuchung zu …g5/…c6 prüft ihre eigenen Eröffnungsfälle im Kernel.

[Frühere Mattvarianten und einzeln nachspielbare Partien](https://github.com/ipt01titus/open-math-agents/tree/e8a381eef1a3e713a97e5f098087e7437a1c4554/research/ChessSecondReplyAudit) · [Offizielle Aufgabenstellung](https://lefttosolve.com/p/wp-first-move-advantage-in-chess)

[Belegpaket mit Lean-Quellen, Originaldaten und Prüfprotokollen](./Schach-g5-c6-Belegpaket.zip)

Eine weitere Suche in den acht offenen Stellungen nach 1.e3 f6 2.Ld3 prüfte die nächstgrößere Mattfrist. Alle 16 Läufe (zwei Programme pro Stellung) erreichten das Zeitlimit von je 300 Sekunden. Für diese acht Stellungen ergibt sich daraus keine neue Mattgrenze. Der Modellkontingentverbrauch ist unbekannt.
