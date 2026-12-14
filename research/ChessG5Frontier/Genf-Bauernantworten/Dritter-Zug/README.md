# Vier einfache Verteidigungen nach 1. e4 e5

**Schwarz kann nach jedem der 29 weißen zweiten Züge mit …c5 oder mit …g5 fortsetzen und anschließend ein Matt bis einschließlich Weiß’ neuntem Zug verhindern.** Dabei darf Schwarz bereits vorab einen der beiden Bauernzüge festlegen. Für den dritten schwarzen Zug reichen dann drei verschiedene Züge. Dieses Ergebnis gilt für den untersuchten Zeitraum. Der Ausgang bei perfektem Spiel bleibt sowohl nach 1. e4 e5 als auch in der Grundstellung offen.

## Spielregel für Schwarz

Vor der Partie wählt Schwarz genau eine Figur für den Rückschlag auf d7. Dafür kommen der Springer b8, der Läufer c8, die Dame d8 und der König e8 infrage. Diese Wahl ergibt vier Repertoires pro Bauernzug. Die Regel für den dritten schwarzen Zug hängt nur vom Zielfeld des dritten weißen Zugs ab.

| Dritter weißer Zug | Schwarz spielt | Nach …c5 | Nach …g5 |
|---|---|---:|---:|
| Schlag auf f7 | Kxf7 | 3 | 3 |
| Schlag auf d7 | Sxd7, Lxd7, Dxd7 oder Kxd7 wie vorab gewählt | 2 | 2 |
| Alle anderen | De7 | 869 | 863 |
| **Legale weiße Zugfolgen** | | **874** | **868** |

Ab Zug vier darf Schwarz frei reagieren. Die Zählung erfasst verschiedene Zugfolgen, auch wenn sie zur gleichen Stellung führen. Die [Tabelle der Eröffnungen](Antworten.csv) gliedert sie nach Weiß’ zweitem Zug auf. Dort stehen die internationalen Figurenbuchstaben.

## Weshalb drei verschiedene Züge nötig sind

Nach 1. e4 e5 stellen vier Angriffe entscheidende Anforderungen. Für die ersten beiden spielt es keine Rolle, welchen der beiden Bauern Schwarz vorschiebt.

1. Nach 2. Dh5 und 3. Dxf7+ ist allein Kxf7 legal.
2. Nach 2. Dg4 und 3. Dxd7+ muss eine der vier genannten Figuren auf d7 zurückschlagen.
3. Nach 2. Dh5 c5 3. Dxe5+ muss eine Figur auf e7 dazwischenziehen. Für die g-Variante erfüllt 2. Dg4 g5 3. De6+ die entsprechende Funktion. Dort kommen zusätzlich zwei Bauernschläge auf e6 infrage. Keiner der Züge aus den ersten beiden Fällen ist hier legal.
4. Nach 2. Lc4 und 3. Dh5 sind weder Kxf7 noch die Rückschläge auf d7 möglich. Von den Kandidaten aus Fall 3 bleibt nur De7. Die Bauernschläge sind hier illegal und sowohl Se7 als auch Le7 erlauben 4. Dxf7#.

Damit scheiden alle kleineren Repertoires schon für den Schutz vor einem Matt im vierten Zug aus. Wer mehr als drei verschiedene schwarze Züge zulässt, kann andere Verteidigungen wählen. Die Zahl drei bezieht sich auf das gesamte Repertoire gegen alle weißen Zugfolgen. In jeder einzelnen Stellung ist genau einer seiner drei Züge legal.

## Was aus den früheren 49 Stellungen wird

Für die [frühere notwendige Bedingung](../Vierter-Zug/README.md) durfte Schwarz nach 2. Dh5 c5 3. Dxe5+ zwischen Se7, Le7 und De7 wählen. Wenn ein Repertoire von höchstens drei Zügen gegen alle weißen Fortsetzungen mindestens remis hält, bleibt allein **3. … De7**. Nach **4. Dxe7+** muss wenigstens eine der Fortsetzungen **Kxe7, Lxe7 oder Sxe7** ebenfalls mindestens remis halten. In allen drei Stellungen sind die Damen abgetauscht und Weiß hat acht gegen sieben Bauern. Die übrigen 46 Stellungen bleiben für die umfassendere Untersuchung relevant. Keine der drei Stellungen ist hier spieltheoretisch entschieden.

## Übertragung auf Weiß

Weiß kann nach 1. e4 e5 selbst 2. c3 und 3. c4 spielen oder 2. g3 und 3. g4. Es folgen die gespiegelten Antworten im vierten weißen Zug, also normalerweise De2, bei einem Schlag auf f2 Kxf2 und bei einem Schlag auf d2 der zuvor festgelegte Rückschlag. Beim Spiegeln werden die Reihen vertauscht und die Farben gewechselt. Alle schwarzen zweiten und dritten Züge wurden für die gespiegelte Zuordnung überprüft. Damit kann auch Weiß ein Matt bis einschließlich des neunten gegnerischen Zuges verhindern. Die zwei Garantien beziehen sich jeweils auf beliebige Gegenwehr. Sie machen keine bestimmte Zugfolge zur perfekten Partie.

## Was geprüft wurde

**Lean.** [rigid](ChessGenevaCover.lean) beschränkt Repertoires mit einer Nichtverlustgarantie über die ganze Partie. [threeInsteadOf49 und initialFromCover](ChessGenevaTransfer.lean) beweisen die Bedingung zum Damentausch und den Bezug zur Grundstellung. [only_legal](ChessGenevaRule.lean) und die sechs Dateien ChessGenevaRows0 bis ChessGenevaRows5 prüfen die Zuordnung der legalen Züge. [minimum_iff](ChessGenevaMinimum.lean) zeigt, dass eine vollständige Verteidigung mit höchstens drei Zügen genau dann existiert, wenn wenigstens eine der vier festen Tabellen für alle weißen Zugfolgen bis zum Partieende hält. Diese letzte Bedingung ist offen.

**Endliche Suche.** Die vier Rückschläge ergeben über alle Zugfolgen 880 bzw. 874 Einträge. Nach Zusammenfassung identischer FEN bleiben 689 bzw. 685 Stellungen. Zwei getrennte Suchprogramme haben auf allen 1.374 Eingaben einen weißen Mattzwang in höchstens sechs weiteren weißen Zügen ausgeschlossen. Beide Suchen erzeugen legale Züge und prüfen erzwungenes Matt ohne Stellungsbewertung. Sie lassen Remisregeln außer Betracht, was die Möglichkeiten des Angreifers höchstens vergrößert. Die Zusammenfassung nach FEN gilt nur für diese Suche.

**Schnittstelle.** [bothSides](ChessGenevaBound.lean) und [nine](ChessGenevaMinimum.lean) leiten aus dem endlichen Mattausschluss die beidseitige Garantie mit den offiziellen Spielregeln ab. Die Ergebnisse der beiden Suchprogramme bleiben numerische Voraussetzungen dieser Lean-Sätze. Der Lean-Kernel hat die Suchbäume selbst nicht nachgerechnet. [Zählungen und Prüfsumme](Ergebnis.json) · [Axiomenprotokoll](Lean-Pruefung.txt)

**Offene Aufgabe.** Für ein Remis nach 1. e4 e5 würde bei einer der vier Tabellen und einem der beiden Bauernzüge die unbeschränkte schwarze Nichtverlustgarantie für jeden Eintrag genügen. Der hier gewählte Weg zur Grundstellung braucht zusätzlich beide Garantien nach 1. e3 e6 und eine schwarze Nichtverlustgarantie nach 1. … e5 gegen die 18 übrigen weißen Erstzüge. Der direkte lokale Check des vollständigen Hauptsatzes erreichte die Rechengrenze. Es wurde kein Lösungs-PR eingereicht.

## Nachprüfung

Das [vorherige Belegpaket](../Reproduzieren.md) beschreibt das vorbereitete Lean-Projekt, die kompilierten Abhängigkeiten und den Bau von Probe und ProbeIndependent. Python benötigt das Paket python-chess. Der erste Aufruf erzeugt die Zugfolgen erneut, prüft die vier minimalen Repertoires gegen sofortiges Matt und vergleicht die Spiegelungen und Zähldaten. Der zweite wiederholt zusätzlich beide vollständigen Mattsuchen. Der dritte prüft die Lean-Module mit den Vorgängern.

```sh
python3 CheckData.py
python3 CheckData.py --engines "$BELEGE/bin" --jobs 4
sh CheckLean.sh "$FORMAL" "$DEPS"
```

[Offizielle Aufgabenstellung](https://lefttosolve.com/p/wp-first-move-advantage-in-chess/agent.txt)
