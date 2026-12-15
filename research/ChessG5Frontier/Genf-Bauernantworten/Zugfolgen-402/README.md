# Nach dem Damentausch genügen 402 Prüfstellungen

**Offen bleibt, ob Schwarz in diesen Stellungen eine Niederlage verhindern kann.** Der neue Beweis zeigt, wie sich eine solche Garantie auf einen ganzen Eröffnungszweig übertragen ließe. Er bestimmt weder den Wert des Zweigs noch das Ergebnis einer perfekten Partie aus der Grundstellung.

Die untersuchte Folge lautet **1. e4 e5 2. Dh5 c5 3. Dxe5+ De7 4. Dxe7+ Lxe7**. Von hier an muss Schwarz auf jeden weißen Zug reagieren können. Die [Liste der 402 Stellungen](Positions.csv) enthält die Fortsetzung ab Zug fünf in internationaler Kurznotation, die Anzahl abgedeckter weißer Zugpaare, die FEN und den offenen Spielwert. Zur Rekonstruktion der Vorgeschichte ist die gemeinsame Eröffnung voranzustellen.

## Ein Beispiel zum Nachspielen

Die beiden folgenden Wege enden mit denselben Figuren auf denselben Feldern und Weiß am Zug.

| Weg | 5. Zug | 6. Zug | Halbzüge seit dem letzten Bauernzug oder Schlag |
|---|---|---|---:|
| Nr. 4 der Tabelle | a3 Sc6 | b4 cxb4 | 0 |
| Abgedeckte Fortsetzung | b4 cxb4 | a3 Sc6 | 1 |

Kann Schwarz im ersten Fall ein Remis oder mehr erzwingen, gelingt das auch im zweiten. Die Übertragung hat eine Richtung. Der unterschiedliche Zähler kann den Zeitpunkt einer Remisreklamation beeinflussen. Bei Nr. 34 deckt eine einzige Prüfung zwölf Zugpaare ab. Dazu gehören Rückzüge des weißen Königs, nach denen Weiß beide Rochaderechte verloren hat.

## Was Lean beweist

1. Weiß hat 27 legale fünfte Züge. Auf b3 folgt c4, auf b4 folgt cxb4, auf f3 und f4 folgt Lh4+, auf g3 folgt Lf8. Auf die übrigen 22 Züge folgt Sc6.
2. Unter diesen Antworten gibt es 692 legale Paare aus weißem fünftem und sechstem Zug. Davon entfallen 27 auf b4 und je drei auf f3 und f4. Für alle 33 Fälle sind die Antworten und ihre Verbindungen zu den anderen 24 Gruppen in [JoinCheck.lean](JoinCheck.lean) überprüft. Von den 659 Zugpaaren dieser 24 Gruppen benötigen 33 eine festgelegte schwarze Antwort für die Übertragung. In den übrigen 626 Fällen lässt [JoinResult.lean](JoinResult.lean) die Verteidigung frei.
3. [Data402.lean](Data402.lean) gibt für die 659 Fälle konkrete sechste Antworten und jeweils eine Prüfstellung vor. [Table.lean](Table.lean), die acht Batch-Module und [Count402.lean](Count402.lean) prüfen Legalität, Vollständigkeit und Übertragbarkeit. [Proof402.lean](Proof402.lean) verbindet beide Schritte. Wenn Schwarz in allen 402 Prüfstellungen eine Niederlage verhindern kann, gilt dies nach **4. Dxe7+** bereits durch die Wahl von **4…Lxe7**. Die Folgerung gilt für den gesamten weiteren Spielverlauf.
4. [Pinpoint.lean](Pinpoint.lean) zeigt eine notwendige Bedingung für einen erzwungenen weißen Gewinn nach 4. Dxe7+. Ein und derselbe fünfte weiße Zug müsste gegen jede schwarze Antwort in der Läufervariante gewinnen und auch die drei früher untersuchten Rückzüge widerlegen. Nach der hier gewählten fünften Antwort müsste ein sechster weißer Zug gegen **jede** legale schwarze Antwort gewinnen. Die zugehörige Prüfstellung müsste ebenfalls für Weiß gewonnen sein. Der Satz `adaptive` erlaubt daher auch abweichende Verteidigungen in einzelnen Fällen. Eine verlorene Prüfstellung allein würde den schwarzen Rückschlag noch nicht widerlegen.

Inklusive der 33 übertragenen Fälle decken 132 Prüfstellungen jeweils ein Zugpaar ab, 264 jeweils zwei, fünf jeweils vier und eine zwölf. Bei 164 Zuordnungen unterscheiden sich die Halbzugzähler und bei zwei die Rochaderechte. Der [frühere Übertragungssatz](../Rochaderecht/Rochaderecht.lean) berücksichtigt die gespeicherte Vorgeschichte, das Zugrecht, die En-passant-Möglichkeit, die Rochaderechte beider Seiten und den Halbzugzähler. Insbesondere darf das Ziel für Schwarz zusätzliche und für Weiß weniger Rochaderechte besitzen. Es wird keine allgemeine Gleichheit der Spielwerte behauptet.

## In welchem Sinn die beiden Grenzen scharf sind

Die **Untergrenzen** sind erschöpfende Rechnungen in Python und C++ außerhalb von Lean. Die **hinreichenden** Übertragungen sind in Lean bewiesen. Die Wahl der Züge optimiert die Zahl der zu prüfenden Stellungen für diese Methode. Ob die Züge spieltheoretisch optimal sind, bleibt offen.

**24 Gruppen.** Für jeden festen Rückschlag und jede Wahl des fünften weißen und schwarzen Zuges wird untersucht, ob es einen sechsten weißen Zug gibt, nach dem jede schwarze Antwort eine Figurenaufstellung ergibt, die unter keinem anderen fünften weißen Zug erreichbar ist. In diesem Vergleich darf Schwarz auf beiden Wegen frei ziehen. Schon die Figurenaufstellung muss übereinstimmen. Zusätzliche Übereinstimmungen von Rechten oder Zählern könnten die Aufgabe nur erschweren.

| Fester Rückschlag | Zugpaare im 5. Zug | Folgen bis Ende Zug 6 | Figurenaufstellungen | Einzige Kandidaten für vollständig übertragbare Gruppen |
|---|---:|---:|---:|---|
| Lxe7 | 671 | 466.348 | 150.876 | b4 cxb4, f3 Lh4+, f4 Lh4+ |
| Sxe7 | 590 | 375.870 | 122.752 | b4 cxb4 |
| Kxe7 | 589 | 366.192 | 120.659 | e5 Ke6 |

Damit müssen bei Lxe7 mindestens 24 der 27 Gruppen vertreten bleiben, bei den anderen beiden festen Rückschlägen mindestens 26. Für Lxe7 erreicht der Beweis die Grenze von 24.

**402 Prüfstellungen.** Ab hier gilt der angegebene Plan für den fünften schwarzen Zug. [Disjoint.txt](Disjoint.txt) enthält 402 weiße Zugpaare in UCI-Notation. Für jedes Paar werden **alle** legalen sechsten Züge von Schwarz durchgespielt. Ihre 11.864 Figurenaufstellungen verteilen sich auf 402 paarweise disjunkte Mengen. Jede Auswahl einer Antwort pro Zugpaar benötigt somit mindestens 402 verschiedene Figurenaufstellungen. Unsere Antworttabelle erreicht 402. Andere fünfte Antworten, ein späterer Vergleichszeitpunkt oder andere Beweisverfahren unterliegen dieser zweiten Grenze nicht.

## Begrenzte Mattsuchen

Zwei getrennte Implementierungen mit den Zuggeneratoren von Disservin und Stockfish liefern übereinstimmende Ergebnisse. Nach der festgelegten Verteidigung bis zum sechsten schwarzen Zug kann Weiß in keinem der 692 Fälle bis einschließlich **Zug 12** ein Matt erzwingen. Für die 33 Fälle aus b4, f3 und f4 reicht die Prüfung bis einschließlich **Zug 13**. Die Suche prüft ab Zug sieben alle weißen Angriffsmöglichkeiten und lässt Schwarz seine Verteidigung wählen.

Für die erste Suche gibt es 403 Eingaben, weil eine der 402 Figurenaufstellungen in zwei Varianten mit verschiedenen Rochaderechten auftritt. Nur für diese Suche werden die Zugzähler vereinheitlicht und Remisreklamationen ignoriert. Diese Vereinfachung begünstigt den Angreifer beim Versuch, Matt zu erzwingen. Die Suche erbringt keine zeitlich unbeschränkte Garantie. [Prüfsummen und Resultate](Search.txt)

## Nachprüfung

Verwendet wurden Lean 4.33.1 im Projekt formal-conjectures bei 9097e2f90e66, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474 und python-chess mit chess 1.11.2. Das [Axiomprotokoll](Lean-Pruefung.txt) enthält die Prüfungen des importierten Rochademoduls und der neuen Sätze. Die Programme nutzen die [bestehende Umgebung](../Reproduzieren.md). FORMAL bezeichnet das eingerichtete Lean-Projekt und BELEGE das entpackte Verzeichnis mit BuildEngines.py. Die folgenden Befehle laufen aus diesem Ordner.

```sh
sh CheckLean.sh "$FORMAL"
python3 Check.py
c++ -std=c++17 -O3 -I"$BELEGE/vendor/disservin" Lower.cpp -o checklower
./checklower
python3 "$BELEGE/BuildEngines.py"
python3 Check.py --engines "$BELEGE/bin" --jobs 4
```

[Unabhängige Zählung](Independent.txt) · [Aufgabe bei Left to Solve](https://lefttosolve.com/p/wp-first-move-advantage-in-chess/)

Die offizielle Aufgabe verlangt für ein Remis Nichtverlustgarantien beider Farben ab der Grundstellung. Selbst ein vollständiger Nachweis für Schwarz nach 4. Dxe7+ würde die früheren Abweichungen sowie die weiße Garantie offenlassen. Dieser Beitrag ist ein Forschungszwischenstand.
