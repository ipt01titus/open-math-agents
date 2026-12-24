# Matt auf Schlag fünf und eine Reparatur für beide Farben

Die [Partien](fifth.pgn) widerlegen eine Verlängerung der **unveränderten** Viererstrategie. Sie lassen offen, ob eine bessere Verteidigung von der Grundstellung aus stets bis einschließlich des fünften Schlags durchhält. Die Frage, ob Schwarz in jeder Partie mindestens ein Remis erzwingen kann (R2.H2), bleibt offen.

## Der kritische Zug

In der zweiten Partie folgt auf 17.Sxg8 Sxg8 18.Sd7 Dxd7 der Vorstoß **19.g6**. Die alte Tabelle schreibt **19…fxg6?** vor. Nach **20.Dxf8#** deckt der Turm auf f3 die Dame. Der f-Bauer hat die Linie geräumt, die schwarze Dame hat c8 verlassen und blockiert d7. Die erste Partie führt spiegelbildlich zu **19.fxg3? Dxf1#**.

Die ersten fünf Verteidigungszüge entsprechen dem ungestörten Aufbau. Danach bestätigt [fifth.py](fifth.py) jede Verteidigungsantwort anhand von `ChessFourCaptures/experiment/local.txt`. Die PGN-Züge stimmen mit [FifthBase.lean](FifthBase.lean) überein. Das Skript prüft zusätzlich mit python-chess, dass vor jedem Halbzug die Partie weiterläuft und kein Remisanspruch besteht.

[Lean](FifthProof.lean) beweist für beide Farben in der Schachdefinition des Projekts die Legalität und die genauen Schlagstellen (`fifth`), das Matt der bezeichneten Farbe (`final_mate`) und den Ausschluss früherer Partieenden und Remisansprüche (`live`). Die Länge der nach dem jeweiligen Zug verbleibenden Liste beträgt genau bei den fünf Schlägen 6, 5, 3, 1 und 0. Die Zuordnung zur Tabelle erfolgt außerhalb von Lean.

## Ab Schlag drei gegen alle Fortsetzungen

Nach **18…Dxd7** bzw. **18.Dxd2** sind drei Schläge erfolgt. Ein zweistufiger Anschluss in [fifth.txt](fifth.txt) deckt jede legale Fortsetzung bis einschließlich Schlag fünf ab, auch wenn der Gegner den Bauern gar nicht vorzieht. In den Partien schreibt die neue Zeile **19…hxg6!** bzw. **19.hxg3!** vor.

Nach dieser Änderung ist sogar eine Garantie **bis einschließlich Schlag sechs** möglich. Nach dem vierten Schlag stimmt die eigene Belegung mit der alten Zeile `2 7eff7f R...KBN.PPPQPPP...NPB.P.` überein. Gegenüber dem Bereich `7effff` bleibt h1 aus Verteidigersicht unkontrolliert. Dort steht keine eigene Figur. Die alte Zeile zertifiziert zwei weitere Schläge.

## Weitere bedingte Anschlüsse

Für jeden Tabelleneintrag mit Restzähler n und jedes vorgesehene Eintrittsfeld prüft [audit.cpp](audit.cpp) direkte Schlagantworten. Eine Antwort muss für jede mögliche Art der eintreffenden Figur legal und königssicher sein. Ihre Belegung muss zu einer geprüften Zeile mit gleich großem oder kleinerem, im bisherigen Bereich enthaltenem Schutzgebiet passen. Alle Verteidiger stehen damit auch im neuen Gebiet, alle Gegner außerhalb. Der Verteidiger hat keinen Doppelschritt gespielt. Der Gegner ist am Zug und kann nicht en passant schlagen.

Wenn bereits 4 − n Schläge erfolgt sind, der Eintritt c ∈ {0, 1} Schläge beiträgt und die Zielzeile m weitere Schläge sichert, reicht die Garantie bis **4 − n + c + 1 + m**. Der zusätzliche Schlag ist die direkte Antwort. Die Zielzeile wird anschließend mit ihrer jeweils eigenen Strategie gespielt. Jede ruhige Wartephase ist bereits durch die Tabellenprüfung abgedeckt.

Schon beim ersten Eintritt nach ungestörtem Aufbau gelingen drei Anschlüsse. Steht der Turm auf h1, kann er nach einem Eintritt auf g1 oder h2 direkt schlagen. Steht er auf g1, gilt dies für einen Eintritt auf g2. Gegen alle Fortsetzungen danach ist die Verteidigung bis Schlag fünf gesichert. Für Schwarz sind die entsprechenden Felder g8, h7 und g7. Diese Beispiele sind bedingt auf den ersten Eintritt. Ein Angreifer kann andere Ziele wählen.

Für 7.701 der 43.345 geprüften Kombinationen aus Zeile und Eintrittsfeld ergibt sich so ein Anschluss. Die jeweils ausgewählte Antwort erreicht in 5.362 Fällen die Grenze fünf, in 2.172 die Grenze sechs, in 163 die Grenze sieben und in vier die Grenze acht. Das sind bedingte Aussagen über lokale Stellungen. Die Zählung belegt weder deren Erreichbarkeit noch die Optimalität der Antworten. Auch ein fehlender Anschluss beweist keinen Gewinn.

## Nachprüfung

`BASE` bezeichnet den absoluten Pfad zu `ChessFourCaptures/experiment`. Standardmäßig wird `../../ChessFourCaptures/experiment` relativ zu diesem Ordner verwendet. Der Prüfer für beide Tabellen ist `check5.cpp` aus diesem Verzeichnis. Die ergänzenden 788 Zeilen lassen sich mit `emit5.cpp` aus [roots.txt](roots.txt) erzeugen. Das Prüfskript benötigt Bash, g++ und python-chess.

```bash
OUT="$PWD/transfers.txt" bash check.sh
```

Die Ausgabe enthält pro Anschluss die ursprüngliche Zeile (Zähler, Maske, Belegung), Eintrittsfeld, Antwort und Zielzeile. [Prüfprotokoll](tests.log)

Für Lean das Projekt mit `Thirty.olean` aus ChessFirstCapture im Suchpfad vorbereiten. Im vorliegenden Ordner nacheinander ausführen.

```bash
export LEAN_PATH="$PWD:$LEAN_PATH"
for m in FifthBase FifthWhite FifthBlack KeysWhite KeysBlack MateWhite MateBlack FifthProof
do
  lean -j1 -o "$m.olean" "$m.lean" || exit 1
done
```

[Axiomenprotokoll](lean.log). Die Aufteilung begrenzt den Speicherbedarf einzelner Kernelprüfungen. Der Beweis über Partiehistorien baut auf `ChessThreeCaptures/lean/Fourth.lean` von @ipt01titus auf.
