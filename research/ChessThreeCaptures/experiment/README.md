# Prüfen der dritten Stufe

Die Programme lesen die festgelegten Züge aus den JSON-Dateien. Die Suche, die diese Zugwahl gefunden hat, wird zur Prüfung nicht benötigt.

## Belegung und Restzähler

In allen Dateien bedeuten die UCI-Koordinaten die Sicht des weißen Verteidigers. Für Schwarz werden die Reihen gespiegelt und die Farben getauscht. Ein Schlüssel beginnt mit der Anzahl ausstehender Schlagzüge. Es folgen die Felder a1 bis h1, a2 bis h2 und a3 bis h3. Die Zeichen `PNBRQK` bezeichnen die eigenen Figuren, ein Punkt ein leeres Feld. Die Punkte auf a3 und h3 sind Platzhalter für die beiden Felder außerhalb des geschützten Bereichs. Dort dürfen gegnerische Figuren stehen.

- [opening.json](opening.json) gibt für die Belegung vor dem Eintritt und das gegnerische Zielfeld eine Antwort mit möglichen Folgezügen vor. Der erste Zug schlägt die eingedrungene Figur. Bleibt der nächste gegnerische Zug außerhalb, geht die Folge weiter. Ein neuer Eintritt löst eine neue Entscheidung aus. Bei nur einem ausstehenden Schlag kann die Verteidigung mit jedem legalen Schlag abschließen. Der Eintrag `king` verweist auf [f2.py](f2.py).
- [roots.json](roots.json) enthält exakt die 65 Einträge, die die Eröffnung an die dauerhafte Strategie übergibt.
- [cert.json](cert.json) ordnet jedem der 278 Einträge einen Wartezug und Antworten auf mögliche Eintrittsfelder zu. `safe` bedeutet, dass der letzte Schlag kein Schach geben kann. `e1d1` wird als Fluchtzug benötigt, wenn tatsächlich Schach gegeben wird. Die anderen Antworten sind Schlagzüge. [table.py](table.py) übersetzt diese Daten in die [Lean-Tabelle](../lean/FortressTable.lean). Der Lean-Kernel prüft deren Inhalt unabhängig vom Übersetzer.

## Vollständigkeit

[verify.py](verify.py) prüft in einem Lauf zuerst die Eröffnung ab beiden Anfangszuständen, dann jede Übergabe und den Abschluss der Tabelle unter allen Antworten. [opening.py](opening.py) prüft auch die Gleichheit der gespiegelten schwarzen Eingangspositionen mit den Stellungen nach allen 20 weißen Anfangszügen. Die Zählung in [counts.py](counts.py) trennt die Farben, damit die Zahlen direkt mit C++ vergleichbar sind.

[crosscheck.cpp](crosscheck.cpp) verwendet die Bitboard-Regeln aus [split.cpp](../../ChessReset118/census/split.cpp) und prüft die Eröffnung auf dem Brett mit den tatsächlichen Farben. Nur für die Wahl des Verteidigungszugs und den Vergleich mit den Tabelleneinträgen werden die Koordinaten umgerechnet. Das Programm teilt mit Python die Antwortdaten. Zugerzeugung, Prüfung der Legalität und Durchlaufen der Varianten sind getrennt implementiert. Die beiden Kontrollgrenzen im Code, fünf weitere Antwortpaare nach Kxf2 und 20 in der C++-Eröffnung, brechen bei Überschreitung mit einem Fehler ab. Die Prüfung nach der Übergabe hat keine solche Grenze.

[audit.py](audit.py) prüft die dauerhafte Strategie zusätzlich mit python-chess. Für jede gegnerische Figur wird jedes Außenfeld als Ausgangsfeld getestet. Weitere gegnerische Figuren können einen solchen Zugang versperren. Sie können keinen zusätzlichen Zugang öffnen, da die eigenen Blockadefiguren feststehen. Eine gegnerische Rochade bleibt außerhalb. Vor jedem gegnerischen Zug ist en passant ausgeschlossen. Die eigene Antwort bleibt im Bereich, auch ihr Weg. Nach der Antwort wird jede mögliche zusätzliche Angriffsfigur auf jedem Außenfeld einzeln auf Schach geprüft. Jeder tatsächliche Angriff hätte auch ohne die übrigen gegnerischen Figuren Bestand. Damit ist eine Kombination beliebig vieler Gegner außerhalb ebenfalls erfasst. Sogar geometrisch mögliche Eintritte, die den Gegner im Schach ließen, werden vorsorglich mitgeprüft.

## Ausführung

```bash
bash test.sh --compare
```

Der Lauf benötigt das Python-Paket `chess==1.11.2`, Bash und g++ mit C++17. Der Test vergleicht außerdem die [Beispiele](examples.pgn) und die [Mattfallen](fourth.pgn) mit der programmierten Zugwahl. Die [Lean-Prüfung](../verify.sh) läuft getrennt.
