# Frühe Landungen von Weiß

Schwarz kann bis einschließlich der fünften weißen Landung ein Matt verhindern, falls **die erste Landung spätestens im fünften weißen Zug erfolgt und entweder kein Schlag oder ein Schlag auf d6 oder h7 ist**. Eine Landung ist ein weißer Zug mit Ziel auf den Reihen 5 bis 8. Für diesen Satz gibt es keine Obergrenze für die Zahl späterer Schläge. Die ersten beiden weißen Züge und alle ersten Landungen durch Bauern sind bereits in `ChessBlackFive/early` behandelt. Hier geht es um die übrigen Fälle der weißen Züge 3 bis 5.

| Weißer Zug | Erste Landungen | Ohne Schlag | Davon Bauern | Schlag auf d6 oder h7 | Hier geprüfte Nichtbauern | Sonstige Schläge |
|---|---:|---:|---:|---:|---:|---:|
| 3 | 1.006 | 974 | 319 | 9 | 664 | 23 |
| 4 | 32.221 | 30.219 | 10.036 | 552 | 20.735 | 1.450 |
| 5 | 950.672 | 867.686 | 294.353 | 22.983 | 596.316 | 60.003 |
| Gesamt | 983.899 | 898.879 | 304.708 | 23.544 | 617.715 | 61.476 |

Die Zahlen zählen Zugfolgen. Ein Zug nach d6 oder h7 ist bei der gewählten Aufstellung in diesen Fällen stets ein Schlag. Die letzte Spalte bezeichnet den Rest außerhalb dieses Tests. Sie enthält keine Aussage darüber, ob Weiß Matt erzwingen kann.

## Übergang zu vier weiteren Landungen

Vor der ersten Landung spielt Schwarz in dieser Reihenfolge Sc6, d6, Le6, Sf6. `early.cpp` prüft alle legalen weißen Züge bis zum ersten Eintritt, die Legalität der schwarzen Antworten und die Einteilung durch `choose`. Der Code spiegelt die Reihen, a8 hat den Index 0. Die Grundstellung nach zusätzlichem Dd7 heißt `standard`. Sobald Weiß erstmals landet, darf Schwarz die weitere Entwicklung anpassen.

Weiß kann jederzeit ein zweites Mal landen. Dann verlangt die konkrete Suche vier Dinge. Der weiße Zug muss legal sein, Schwarz muss einen legalen Zug finden, alle legalen weißen Fortsetzungen müssen überstanden werden und beim Erreichen der fünften Landung muss Schwarz schachfrei sein oder eine legale Abwehr besitzen. Die Suche darf schon vorher mit einem hinreichenden lokalen Beweis für alle noch ausstehenden Landungen enden. Bei abgelaufenem Suchbudget ist ein solcher Beweis weiterhin erforderlich. Die Suche aus `ChessBlackFive/early/second_pieces.cpp` erhält in der Regel bis zu vier weitere weiße Züge. Für die Kombination Dh5 mit Lc4 und Lxe6 erhält sie fünf. Damit sind beliebig viele Zwischenzüge außerhalb der schwarzen Hälfte zulässig.

Bleibt die zweite Landung aus, gibt es höchstens eine weiße Figur in der schwarzen Hälfte. Sie kann nur unverändert stehen bleiben oder abziehen. In beiden Fällen kennt Schwarz nach Abschluss der Entwicklung die lokale Stellung. Die geometrischen Prüfungen aus `ChessBlackFive/optional` erlauben beliebige weiße Figuren außerhalb des Gebiets. Deshalb spielt die Ankunftszeit der verbliebenen Figur dort keine Rolle. Die Übergabe verlangt die übereinstimmende schwarze Aufstellung und die passende Seite am Zug.

| Gruppe | Erste Landung | Geprüfte Fortsetzung, solange Weiß nicht erneut landet |
|---|---|---|
| 1 | Figur und Feld aus `immediate` | Übergabe unmittelbar nach Abschluss der Grundstellung an `turnfive.cpp`. Diese Prüfung erlaubt auch eine leere schwarze Hälfte auf weißer Seite. |
| 2 | L oder D auf a5, h5, g6 oder S auf a6, g6, d5, f5 | Nach Fertigstellung der Grundstellung zusätzlich einen weißen Zug betrachten. Bleibt die Figur stehen, ist Schwarz am Zug und `rankproof.cpp` oder `extra.cpp` mit Turm a8 gilt. Ist sie abgezogen, ist Tc8 über die Variante ohne optionalen Angreifer gedeckt. |
| 3 | Noch unbesetztes d7, e6 oder f6 | Lxd7 nebst Le6, unmittelbar Lxe6 oder Sxf6. Die Grundstellung wird ohne weißen Eindringling erreicht. |
| 4 | Schlag auf d6 oder h7 | Sofort cxd6 bzw. Txh7. Nach Abschluss der Entwicklung ist es genau die Stellung aus `pairProof` in `extra.cpp` mit Turm a8. |
| 5 | Se5 | Nach Abschluss der Grundstellung Sxe5 und Sc6. |
| 6 | Sg5 | Nach Abschluss der Grundstellung h6 und hxg5. Nach hxg5 prüft `afterHxg5` jeden legalen weißen Zug nach h8 konkret und jedes andere Ziel lokal. Auf einen Zug außerhalb folgt Tg8. |
| 7 | Sh6 | Nach Abschluss der Grundstellung gxh6, Tg8 und Tg6. Die lokale Prüfung nach Tg6 deckt vier weitere Landungen ab. |

Die Fortsetzungen der Gruppen 5 bis 7 beschreiben den Fall, dass der Springer zunächst stehen bleibt. Der Code prüft auch den Abzug und darf früher in eine lokal zertifizierte Stellung wechseln. Ein En-passant-Recht nach einem weißen Doppelschritt beim Übergang in Gruppe 2 braucht Schwarz nicht zu nutzen. Vor einem eventuellen schwarzen Doppelschritt g5 steht kein weißer Bauer auf Reihe 5, weil die einzige Landung durch eine andere Figur erfolgte.

`remaining` verwendet einen eigenen Speicher für vollständige Stellungen nach genau einer Landung und mit Schwarz am Zug. Er übernimmt ausschließlich erfolgreiche Beweise und vergleicht auch die Zugrechte und das En-passant-Feld. Bereits bewiesene Stellungen benötigen keine zweite Prüfung derselben Fortsetzungen. Die Spalten `second`, `local` und `reuse` in `early.log` zählen daher Besuche im Suchprogramm. Die Spalte `first` zählt alle Zugfolgen zur ersten Landung. `count_early.py` reproduziert diese Zahlen in normalen Koordinaten mit python-chess 1.11.2 und prüft, dass alle vorkommenden Gruppen im Protokoll genau einmal erfolgreich sind.

## Nachprüfung

Mit GNU C++17, Bash, Python 3 und `chess==1.11.2` aufrufen. Das Argument gibt den Pfad zur bereits veröffentlichten Variante `ChessBlackFive` mit den Unterordnern `search` und `optional` an.

```bash
bash replay_early.sh /path/to/ChessBlackFive
```

Der Lauf prüft die drei geometrischen Abhängigkeiten und alle hier behandelten Gruppen. Der ältere Nachweis für erste Landungen durch Bauern und für den zweiten weißen Zug lässt sich im Ordner `ChessBlackFive` mit `bash replay.sh early` prüfen. Die Schachsuche liefert einen rechnerischen Teilbeweis. Eine formale Lean-Verifikation der Suche und ein allgemeiner Beweis für R2.H2 stehen aus.

