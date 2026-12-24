# Mattabwehr bis zum zweiten eigenen Schlag bei ungestörtem Aufbau

**Für beide Farben gibt es eine bedingte Garantie.** Wenn der Gegner während des Aufbaus die drei heimischen Reihen der Verteidigung nicht betritt, kann die Verteidigung ein Matt bis einschließlich ihres zweiten eigenen Schlags verhindern. Die Hauptvariante braucht 18 eigene Aufbauzüge. Nach dem Aufbau sind sämtliche legalen gegnerischen Fortsetzungen erfasst.

Der Gegner darf beliebig oft schlagen, soweit die Stellung es zulässt. Gezählt werden allein die Schläge der verteidigenden Farbe. Sie muss den zweiten Schlag nicht erzwingen. Falls die Partie vorher endet, darf sie dabei nicht verlieren. Die Garantie endet mit dem zweiten eigenen Schlag. Sie erfasst kein mögliches Matt im gegnerischen Zug unmittelbar danach.

Der Nachweis ist eine externe C++-Prüfung. Bei frühem Eindringen in die drei Reihen greift der Beweis nicht. Weder die unbedingte Zweischlagfrage aus der Grundstellung noch R2.H2 ist damit entschieden.

## Die vier geprüften Zugfolgen

Alle Koordinaten beziehen sich auf die Verteidigung mit Weiß. Für Schwarz werden Farben und Reihen gespiegelt. Die drei heimischen Reihen liegen für Schwarz auf den Reihen 6 bis 8. Das zusätzliche Feld f4 wird zu f5.

| Folge | Bedingung während des Aufbaus | Erster Wartezug | Tabelle |
|---|---|---|---|
| [18 Züge](plan18.txt), kurze Rochade | drei heimische Reihen | Sa2–c1 | [213 Zeilen](table20.txt) |
| [20 Züge](plan20.txt), König zu Fuß | drei heimische Reihen | Sa2–c1 | [213 Zeilen](table20.txt) |
| [16 Züge, Variante b](plan16b.txt) | drei heimische Reihen, zusätzlich kein Gegner auf f4 vor dem 3. und 4. eigenen Zug | Td2–c2 | [188 Zeilen](table16.txt) |
| [16 Züge](plan16.txt) | wie Variante b, zusätzlich kein Gegner auf f4 vor dem 5. eigenen Zug | Td2–c2 | [188 Zeilen](table16.txt) |

In der kürzeren Variante b zieht der Läufer nach Lf4 sofort weiter nach g3. Die Zusatzbedingung gilt nur während dieser Passage. Keine Folge beansprucht minimale Länge. [Acht Beispiele](examples.pgn) zeigen den Aufbau und je zwei eigene Schläge am Brett.

Für die Hauptvariante spielt Weiß bei ungestörtem Aufbau **Sc3, a3, d3, e3, g3, Ld2, f3, Lh3, Sa2, Se2, 0–0, Lc3, Kh1, Sg1, Tf2, Te2, Df1, Dg2**. Wenn der Gegner weiterhin außerhalb bleibt, pendelt der Springer zwischen a2 und c1. Die andere Zielstellung nutzt den Turm zwischen d2 und c2.

## Was wird geprüft?

Die Suche nach Aufstellungen variierte die Figurenverteilung und bewertete, wie viele zweite Eintritte nach der jeweils besten ersten Rücknahme ungedeckt blieben. Die eigentliche Garantie lässt sich unabhängig von dieser Suche anhand der beiden Tabellen prüfen.

[check.cpp](check.cpp) beginnt mit den eigenen Figuren der Grundstellung. Für jeden Aufbauzug prüft es freie Zugwege und die Sicherheit des Königs. Gegen einen Angriff von einem beliebigen Feld außerhalb des Bereichs genügen zwei Tests. Eine Dame deckt alle möglichen geraden und diagonalen Angriffe einschließlich der Angriffsmuster von König und Bauer ab. Springer werden gesondert behandelt. Für die kurze Rochade prüft das Programm die Rechte, die freien Felder, Angriffe auf e1, f1 und g1 sowie die Sicherheit in Durchgangs- und Endstellung. Der letzte Zug jeder Folge muss exakt die Startbelegung der zugehörigen Tabelle erzeugen.

Eine Tabellenzeile enthält Restzähler, Bereichsmaske, eigene Belegung, einen Wartezug und 24 Antworten für die Felder a1 bis h3. Zu Beginn jeder Zeile ist der Gegner am Zug, alle eigenen Figuren stehen im Bereich und alle gegnerischen außerhalb. Die drei heimischen Reihen bilden anfangs den gesamten Bereich.

1. Bleibt der Gegner außen, ändert sich die lokale Belegung nicht. Der Wartezug muss wieder eine geprüfte Zeile herstellen.
2. Dringt eine Figur ein, kann die Verteidigung sie in den meisten Fällen sofort schlagen. Das reduziert den Restzähler um eins. Bei null ist das Ziel erreicht. Andernfalls muss die nächste Zeile vorhanden sein. Ein gegnerischer König kann ein Feld mit einer solchen Deckung nicht legal betreten.
3. Eine Antwort mit führendem Minus gibt das Eintrittsfeld aus dem kontrollierten Bereich frei. Die Verteidigung spielt einen ruhigen Zug. Der Zähler bleibt unverändert. Zug und Anschluss müssen selbst dann funktionieren, wenn das freigegebene Feld fortan beliebig besetzt ist.

Alle möglichen ankommenden Figuren einschließlich Umwandlungen werden berücksichtigt. Eigene Doppelschritte kommen nicht vor. Der Gegner kann daher nie durch en passant eine zweite lokale Änderung verursachen. Die gegnerische Rochade bleibt vollständig außerhalb. Wartezyklen sind zulässig, weil die Sicherheitsbedingung bei jedem Durchlauf erneut gilt und ein früheres Remis günstig ist.

| Geprüfte Tabelle | Eintrittstypen | Antworten durch Schlagen | Verkleinerungen des Bereichs |
|---|---:|---:|---:|
| 18 und 20 Züge | 12.692 | 3.732 | 125 |
| beide 16er-Folgen | 10.442 | 3.128 | 122 |

## Warum der bisherige Warteplan nicht einfach übernommen wurde

Die [acht Gegenbeispiele](c2.pgn) betreffen ausschließlich die Vorgabe, bei jedem Eintritt sofort zu schlagen. Beim alten Aufbau der Viererstrategie können gegnerische Springer von b4 und d4 nacheinander auf c2 einschlagen. Auf das erste Schach ist Dxc2 der einzige Schlagzug. Nach dem zweiten Schach sind Kd1 und Kd2 die einzigen legalen Züge. Das gilt bei beiden Turmstellungen des Warteplans und für beide Springerreihenfolgen. [obstruction.py](obstruction.py) prüft auch die gespiegelten Partien. Diese Spiele widerlegen keine Strategie, die ruhige Abwehrzüge zulässt.

## Reproduktion

Bash, g++ mit C++17 und das Python-Modul `chess` werden benötigt. `BASE` bezeichnet den absoluten Pfad zu `ChessFourCaptures/experiment`. Standardmäßig wird `../../ChessFourCaptures/experiment` relativ zu diesem Ordner verwendet.

```bash
bash check.sh
```

[Prüfprotokoll](checks.log). Das Skript prüft jeden Aufbau mit der zugehörigen Tabelle, erzeugt beide Tabellen erneut, spielt alle 16 Partien nach und vergleicht die Dateien byteweise. [emit.cpp](emit.cpp) verwendet die Bitboard-Routinen aus `search5.h`. Die Prüfung verwendet die getrennte Feldgeometrie aus `soft_five.hpp`. Beide Programme beruhen auf den Vorarbeiten zu ChessFourCaptures von @ipt01titus.
