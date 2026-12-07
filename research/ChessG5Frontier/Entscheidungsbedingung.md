# Was bei einem erzwungenen Sieg für Weiß oder Schwarz gelten müsste

**Falls die perfekte Partie überhaupt einen Sieger hat, muss Weiß auf jeden der acht möglichen schwarzen Bauern-Doppelschritte mit einer bestimmten Eröffnung reagieren können, nach der ausnahmslos jeder zweite schwarze Zug verliert.** Das gilt sogar dann, wenn Schwarz die Grundstellung gewinnt. Welche beiden weißen Züge den Gewinn erzwingen würden, kann vom gewählten schwarzen Doppelschritt abhängen. Der Satz benennt keine der Gewinnstellungen ohne diese Voraussetzung.

Am deutlichsten ist das bei **1…e5**. Es müsste einen weißen Erstzug und einen dazu passenden zweiten weißen Zug geben, nach denen **alle mindestens 26 legalen schwarzen Antworten** bei perfektem Spiel zu Weißsiegen führen. Bei **1…g5** müssten unter den verlorenen Antworten sowohl **2…c6** als auch **2…Sc6** sein. Für beide haben die unabhängigen Mattsuchen in jeder erreichbaren Stellung bereits ausgeschlossen, dass Weiß bis zu seinem achten Zug ein Matt erzwingen kann.

## Warum das sogar bei einem angenommenen Schwarzsieg gilt

Der vorausgegangene Lean-Beweis verbindet die beiden Farben über einen zusätzlichen weißen Bauernschritt. Könnte Schwarz auf einem fest gewählten Bauern-Doppelschritt gegen jeden weißen Erstzug mindestens Remis halten, würde diese Strategie mit vertauschten Farben auch Weiß eine Verteidigung geben. Dann wäre die Grundstellung remis. Unter der Annahme eines Siegers muss daher für jeden der acht Doppelschritte ein weißer Erstzug existieren, nach dem Weiß gewinnt. Weiß ist dort wieder am Zug. Mindestens eine seiner Fortsetzungen behält den erzwungenen Sieg gegen **jede** schwarze Antwort. Genau diese Reihenfolge der Entscheidungen prüft `ChessDecisivePrefixes.decisivePrefix` im Lean-Kernel. Für Bauern- und Schlagzüge bestätigt `decisiveFresh` den Weißsieg auch mit leerer Stellungshistorie und Halbzugzähler null.

## Wie viele öffentlich nachprüfbare Fälle das umfasst

| Schwarzer Erstzug | Wenigstens so viele legale Antworten nach jedem zweiten weißen Zug | Davon mindestens so viele Kandidaten mit ausgeschlossener weißer Mattführung bis Zug 7 |
|---|---:|---:|
| …a5 | 18 | 3 |
| …b5 | 18 | 3 |
| …c5 | 19 | 2 |
| …d5 | 5 | 2 |
| …e5 | 26 | 3 |
| …f5 | 1 | 1 |
| …g5 | 18 | 2 |
| …h5 | 18 | 3 |

Unter der Siegvoraussetzung wären das zusammen mindestens **123 gewonnene Vier-Halbzug-Verläufe**. Nach Bereinigung von Zugumstellungen bleiben mindestens **111 verschiedene Figurenaufstellungen**, zu denen jeweils ein erzwungener Weißsieg mit der tatsächlich erreichten Vorgeschichte gehören würde. Eine separate Zählung, die nur zweite schwarze Bauern- und Schlagzüge zulässt, ergibt mindestens **61 verschiedene Figurenaufstellungen** mit einem Weißsieg auch bei leerer Vorgeschichte.

Mindestens **19** der erforderlichen Weißsiege müssten auf verschiedenen Brettern liegen, auf denen Weiß bis einschließlich seines siebten Zuges kein Matt erzwingen kann. Bei mindestens zwei davon gilt dies bis einschließlich seines achten Zuges. Für diese Grenzen wurden die schon vollständig durchsuchten zweiten schwarzen Züge …g6, …c6 und …Sc6 herangezogen. Der verbleibende entscheidende Schritt wäre entweder der Nachweis einer bis zum Partieende ausreichenden Verteidigung oder eine vollständige Gewinnstrategie.

## Prüfung

Der Lean-Kernel hat die strukturelle Aussage und alle 160 einzelnen Eröffnungszertifikate geprüft. Die acht daraus folgenden Anzahlen summieren sich auf 123. Der Summenschritt wurde separat mit den acht Untergrenzen als Voraussetzungen kompiliert. Beim Zusammenführen der Quellen für `Chess123Branches.count` brach die Verbindung ab. Ein abschließendes Kernelprotokoll für diesen zusammengesetzten Satz liegt nicht vor. Die späteren Untergrenzen über verschiedene Figurenaufstellungen verwenden die externe Aufzählung. Für die Zahlen wurden die 81.707 legalen Vier-Halbzug-Verläufe mit einem schwarzen Bauern-Doppelschritt als erstem schwarzen Zug vollständig aufgezählt. Python-chess und Disservin stimmen für jeden Eröffnungsverlauf über die anschließenden Figurenaufstellungen und das Zurücksetzen des Halbzugzählers überein. Um doppelte Brettbilder auszuschließen, ordnet die Auswertung jede Figurenaufstellung genau einem der acht Erstzüge zu. Sie verwendet die Reihenfolge a, b, c, h, e, g, d, f und nimmt pro Erstzug das Minimum über alle weißen Zugfolgen. So ergibt die Summe eine garantierte Untergrenze für jede mögliche Wahl der acht Gewinnvarianten.

Die Dateien in diesem Verzeichnis ergänzen das Belegpaket. Zum Nachrechnen das Paket entpacken und `python3 DecisiveCount.py /pfad/zum/entpackten-paket` mit python-chess 1.11.2 ausführen. Für den unabhängigen Vergleich zusätzlich `CheckDecisiveBoards.cpp` mit dem mitgelieferten Disservin-Header bauen und dessen Ausgabe als `decisive-boards.tsv` in dieses Verzeichnis mit den entpackten Daten schreiben. Der Aufruf prüft dann auch den zweiten Zugerzeuger. Der Lean-Satz lässt sich nach dem Bau der Paketabhängigkeiten gegen dieselbe Version der Aufgabenstellung kompilieren. Die Dateien mit den Zählwerten und dem Lean-Axiomprotokoll sind beigefügt.

[267 Stellungen für den Remisbeweis](./Ergebnis.md) · [Belegpaket](./Schach-g5-c6-Belegpaket.zip)

[Zusatzpaket mit den numerischen Lean-Zertifikaten](./Schach-erzwungene-Antworten.zip) · [64 Stellungspaare mit einer unbedingten Verteidigung](./Gespiegelte-Eroeffnungen.md)
