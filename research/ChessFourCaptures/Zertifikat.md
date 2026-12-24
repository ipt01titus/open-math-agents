# Das lokale Zertifikat ab dem fünften eigenen Zug

Für Schwarz werden Farben und Reihen gespiegelt. Im Folgenden spielt Weiß die Verteidigung. Bei ungestörtem Aufbau zieht Weiß Sc3, d3, Le3, Dc1 und Sf3. Dann ist der Gegner am Zug.

| Reihe | a | b | c | d | e | f | g | h |
|---|---|---|---|---|---|---|---|---|
| 3 | ? | · | S | B | L | S | · | ? |
| 2 | B | B | B | · | B | B | B | B |
| 1 | T | · | D | · | K | L | · | T |

Hier bezeichnet B einen Bauern. Auf a3, h3 und den Reihen 4 bis 8 dürfen beliebige gegnerische Figuren stehen. Der kontrollierte Bereich umfasst a1 bis h2 und b3 bis g3. Leere kontrollierte Felder tragen einen Punkt. Der Gegner hat kein Recht zum Schlagen en passant. Das Zertifikat gilt für jede legale Stellung dieser Form, unabhängig von der Anzahl bisheriger ruhiger Züge. Die gesonderte Eröffnungsprüfung verbindet diese Aufstellung mit der Grundstellung. Bei einem gegnerischen Zug außerhalb des Bereichs kann der Turm zwischen h1 und g1 pendeln.

## Bedeutung einer Zeile

Eine Tabellenzeile enthält die Zahl der noch ausstehenden Schlagzüge, eine hexadezimale Maske für den kontrollierten Bereich, die 24 Felder a1 bis h3 mit englischen Figurenbuchstaben, einen Wartezug und 24 Antworten nach Zielfeld des Gegners. Das niedrigste Bit steht für a1. Ein nicht gesetztes Bit lässt dort jede gegnerische Figur zu. Die obige Stellung hat die Maske `7effff` und die Zeichenfolge `R.Q.KB.RPPP.PPPP..NPBN..`.

- Ein gewöhnlicher Zug in UCI-Koordinaten schlägt die eingedrungene Figur. Das verbraucht eine Einheit zusätzlich zu einem eventuellen gegnerischen Schlag.
- Ein Minus vor dem Zug nimmt das Eintrittsfeld aus dem kontrollierten Bereich heraus. Die Verteidigung macht einen ruhigen Zug und garantiert ihre Sicherheit auch bei beliebiger gegnerischer Besetzung dieses Feldes.
- Ein Punkt steht für ein Feld außerhalb des Bereichs oder ein unerreichbares Ziel.
- Ein Ausrufezeichen verlangt, dass der letzte gegnerische Schlag ohne Matt endet.
- Ein Stern bezeichnet einen gesonderten Nachweis mit genau einem verbleibenden Schlag.

Der Prüfer geht von allen als Startzeilen angegebenen Stellungen aus. Bei jedem Übergang mit positivem Restzähler muss der Folgezustand wieder enthalten sein. Er prüft für jedes Zielfeld, welche Figur dort landen kann. Für unbekannte Felder gelten gegnerische Angriffslinien vorsorglich als frei, eigene Zuglinien dagegen als versperrt. Die Zugmöglichkeiten des Gegners werden so überschätzt. Gegen Angriffe von außen berücksichtigt der Prüfer auf jedem unbekannten Feld Dame und Springer. Das deckt auch die übrigen Angriffsarten ab. Eine gegnerische Rochade bleibt außerhalb des Bereichs. Alle eigenen Bauernzüge sind einfache Schritte oder diagonale Schläge. Damit besteht am nächsten gegnerischen Zug kein Recht zum Schlagen en passant.

## Noch ein Schlagzug bei bekannter gegnerischer Figur

Bei einem Stern sucht `soft_five.hpp` für jede mögliche Art des Eindringlings eine Antwort. Kann die Verteidigung legal schlagen, ist die Aufgabe erledigt. Sonst zieht sie ruhig und verfolgt die bekannte Figur weiter. Der Prüfer behandelt jeden möglichen Zug dieser Figur, jeden Eintritt einer weiteren Figur und den Fall, dass der Gegner im kontrollierten Bereich nichts ändert.

1. Bleibt alles unverändert, kann die Verteidigung den Eindringling schlagen oder zwischen zwei vollständig geprüften Stellungen pendeln.
2. Bewegt sich die bekannte Figur innerhalb des Bereichs, prüft das Programm jede mögliche Landung einschließlich Umwandlungen. Gab es beim Eintritt genau ein mögliches Ursprungsfeld, darf dieses Feld für die unmittelbar folgende Weiterbewegung als leer gelten. Das Programm nutzt diese Information nur dann, wenn die Verteidigung nach einem gegnerischen Abwartezug sofort schlagen könnte. In einer Pendelschleife verfällt diese Information.
3. Verlässt die bekannte Figur den Bereich, führt ein geprüfter Zug auf zwei durch einen reversiblen Zug verbundene Aufstellungen. Bei einem erneuten Eintritt kann der Prüfer dieselbe Aufgabe wiederholen. Er schließt einen Kreis nur bei identischer Belegung, identischem Kontrollbereich, gleichem Zugrecht und gleichem Restzähler. Die Suchgrenze von zwei offenen Rückkehrfällen verwirft tiefer liegende Versuche. Sie begrenzt die Länge der abgedeckten Partien nicht.
4. Eine zusätzliche Möglichkeit besteht in der Kontrolle äußerer Felder bis zur vierten Reihe. Für jede eigene Figur außer dem König prüft das Programm, ob ihr Wegnehmen den eigenen König sicher lässt. Steht ein Gegner auf ihrer offenen Angriffslinie, kann sie die erste gegnerische Figur schlagen. Ein gegnerischer König als erstes Ziel wäre bereits im Schach, was nach seinem eigenen legalen Zug unmöglich ist. Analog gilt das für Springer und Bauern. Gibt es keinen solchen abschließenden Schlag, sind die geprüften äußeren Felder leer. Mit der entsprechenden Teilmenge dieser Felder kann die Verteidigung den Bereich vorübergehend erweitern. Der Prüfer verwendet nur Felder, die auch nach dem eigenen Zug noch bewacht werden. Die Annahme der Leere gilt vor dem nächsten gegnerischen Zug. Spätere Landungen werden wieder einzeln geprüft. Der Prüfer kontrolliert dann auch jeden Eintritt auf diese Felder.

Sinkt der Restzähler durch einen gegnerischen Schlag auf null, reicht es aus, Schach auszuschließen oder einen legalen Ausweg zu zeigen. Dieser Ausweg belegt, dass der vierte Schlag kein Matt war. Er gehört nicht mehr zum garantierten Abschnitt. Vorzeitige Remisenden und eigene Siege sind für die Aussage günstig. Der lokale Nachweis verwendet keine freiwilligen Remisansprüche.

## Sonderfall des ersten Schlags auf b2

Nach Sc3, d3 und Le3 kann der Gegner schon auf b2 schlagen. Der Zweig `b2.hpp` prüft dann Dc1 und alle legalen Fortsetzungen des Gegners auf dem vollständigen Brett. Die Dame greift die Figur auf b2 an und deckt den Turm a1. Auf ein Schach durch Schlagen auf c3 kann der Läufer nach d2 dazwischenziehen. Je nach Rückzug kann die Verteidigung unter anderem mit Sf3, Tb1, Tb3 und Dd2 eine Stellung mit nur noch drei ausstehenden Schlägen erreichen.

Jeder Übergang vom vollständigen Brett auf eine Tabellenzeile setzt voraus, dass alle Verteidiger im kontrollierten Bereich stehen, sich dort keine gegnerische Figur befindet und kein Recht zum Schlagen en passant besteht. Das Programm schreibt die tatsächlich erreichten Übergänge in die gemeinsame Liste der zu prüfenden Startzeilen. Für diesen Zweig allein ergeben sich 76.637 geprüfte Stellungen mit Zugplan, 2.546.851 gegnerische Fortsetzungen und 99 verschiedene Startzeilen.

## Tabelle und Prüfprogramme

[local.txt](experiment/local.txt) enthält die gemeinsame Tabelle für alle [Startzeilen](experiment/roots.txt), einschließlich der alternativen Verteidigung gegen die beiden alten Mattfallen. [check5.cpp](experiment/check5.cpp) und [soft_five.hpp](experiment/soft_five.hpp) lesen die Zeilen und prüfen sie ohne Rückgriff auf das Programm, das die Tabelle erzeugt hat. Die Sternfälle werden während der Prüfung gelöst. Sie können zusätzliche Zwischenstellungen verwenden, die keine eigenen Zeilen haben.

Die folgende Prüfung läuft aus dem Verzeichnis `experiment`. Sie benötigt g++ mit C++17 und aktivierten Assertions.

```bash
g++ -std=c++17 -O3 check5.cpp -o check5
./check5 local.txt roots.txt
```

Der vollständige Lauf erreicht 2.550 Zeilen und 153.445 Kombinationen aus Zeile, Zielfeld und ankommendem Figurentyp. Nach Zielfeld zusammengefasst sind es 20.362 direkte Schläge, 94 Verkleinerungen des Bereichs, 823 gesonderte Prüfungen und 22.066 abschließende Mattprüfungen. Diese Zahlen beschreiben die Tabelle. Sie zählen keine vollständigen Partien.
