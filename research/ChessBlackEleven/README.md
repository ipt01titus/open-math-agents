# R2.H2 · Sechs Landungen mit bis zu drei Schlägen

**Behauptung.** Aus der Grundstellung kann Schwarz ein Matt bis einschließlich der sechsten weißen Landung verhindern, sofern bis dahin höchstens drei Landungen schlagen. Jede weiße Bewegung mit Ziel auf den Reihen 5 bis 8 zählt, auch eine Versetzung innerhalb dieser Hälfte. Die drei Schläge dürfen an beliebigen Stellen stehen. Der sechste Zug dieser Art kann selbst der dritte Schlag sein.

Bei einer früheren vierten Schlaglandung gilt der Schutz bis unmittelbar vor ihr. Bleiben die sechste Landung und der vierte Schlag aus, gilt er bis zum Partieende. Die Anzahl der Zwischenzüge ist nur durch die Spielregeln begrenzt.

Der Nachweis kombiniert die [bisherige Untersuchung](../ChessBlackTen/SEARCH.md) mit den dort noch offenen [815 Zugfolgen](../ChessBlackTen/logs/remaining.log). Er ist ein rechnerischer Schachnachweis unter den dort erläuterten Modellannahmen. Die Verbindung der Programme mit den ursprünglichen Lean-Regeln ist nicht formal verifiziert. Die [Lean-Reduktion](../ChessBlackTen/lean/ThreeStrikes.lean) trennt mit `ThreeStrikes.entrance` den Aufbau von der Restaufgabe. Aus keiner dieser Rechnungen folgt [R2.H2](https://lefttosolve.com/p/wp-first-move-advantage-in-chess.R2.H2) selbst. Die [allgemeine Reduktion](../ChessBlackFour/lean/Landings.lean) verlangt 5.899 Landungen ohne Schlaggrenze.

## Wo Schwarz entscheiden muss

Bis zur ersten Landung spielt Schwarz wie bisher …Sc6, …d6, …Le6, …Sf6, …Dd7 und dann Ta8–c8–a8 im Wechsel. Die frühere Arbeit erledigt alle Fälle außer 24 ersten Landungen im zweiten Zug und 791 im dritten Zug auf Reihe 5. Alle 815 sind schlagfrei. Nach ihnen sind fünf weitere Landungen und drei Schläge erlaubt.

In diesen Fällen führt Schwarz die Reihenfolge bis einschließlich …Sf6 fort, **solange keine zweite Landung eintritt**. Das bedeutet etwa nach 1.e4 Sc6 2.Dh5 zunächst …d6. Nun darf Schwarz auf 3.Lb5 mit …Sf6 reagieren. Auf einen Zug in die untere Hälfte folgt stattdessen …Le6. Die Wahl hängt jeweils nur von der schon gespielten Partie ab.

| Erste Landung | Geprüfter Weißzug | Zweite Landungen | Züge auf Reihen 1 bis 4 |
| --- | --- | ---: | ---: |
| 2 | 3 | 88 | 595 |
| 2 | 4 nach Zwischenzug | 2.770 | 15.195 |
| 3 | 4 | 3.866 | 19.762 |

Die Zeilen zählen Fortsetzungen, nicht verschiedene Brettstellungen. Jeder der 595 Zwischenzüge der ersten Zeile führt zur zweiten Zeile. Auch der Rückzug der eingedrungenen Figur zählt als Zwischenzug. [count.py](search/count.py) prüft mit python-chess die legalen Aufbausequenzen und die Aufteilung nach Zielen. Die [Zählung](logs/audit.log) enthält je Zeile die erste Zugnummer, das Zielfeld (a8 = 0, h5 = 31), die Nummer des letzten schwarzen Aufbauschritts, die Zahl der ersten Landungen, die zweiten Landungen, die Zwischenzüge und darin die Fälle mit leerer oberer Hälfte.

## Zweite Landung bis zum vierten Zug

Für jede der 6.724 Fortsetzungen muss Schwarz jetzt eine Antwort finden, die noch vier Landungen absichert. Hat die zweite Landung geschlagen, bleiben zwei Schläge, sonst drei. Das Zielfeld genügt zur Ermittlung des Schlags, weil die schwarze Aufstellung bis dahin feststeht und kein schwarzer Doppelschritt vorkam.

[early.cpp](search/early.cpp) erzeugt die vollständigen Partien bis zur Verzweigung. Bei einer zweiten Landung testet es legale Schwarzantworten und danach alle zulässigen Weißzüge. [trio.hpp](search/trio.hpp) kann die vollständige Stellung für bis zu zwei zusätzliche schwarze Antworten behalten, bevor es auf [alert3.hpp](../ChessBlackTen/search/alert3.hpp) übergeht. Die Tiefengrenze darf nur zum Verwerfen eines Versuchs führen. Ein erfolgreicher Übergang verlangt eine lokale Verteidigung für das gesamte Restbudget. Eine letzte Landung mit Schach erfordert noch eine legale Abwehr.

Die zusätzliche Möglichkeit betrifft **drei weiße Figuren in der oberen Hälfte**. Die Suche darf ein von Weiß besetztes Feld außerhalb der achten Reihe aus dem beobachteten Bereich entfernen. Die Figur wird dem möglichen weißen Außenbestand zugeschlagen. Ein schwarzer Zug über das ausgeblendete Feld ist verboten. Mögliche Angriffe von dort werden berücksichtigt. Alternativ nimmt Schwarz eine der drei Figuren und blendet erst danach eine weitere aus. Im ersten Fall ist noch eine echte schwarze Antwort erforderlich. Im zweiten ist der Schlag diese Antwort.

Das Weglassen kann eine spätere weiße Landung ungezählt lassen. Das erhöht das für Weiß noch zugelassene Budget. Einen Schlag auf Schwarz kann die Rechnung so nicht verlieren, da alle schwarzen Figuren im beobachteten Bereich bleiben und ein offenes schwarzes en passant ausgeschlossen ist. Eine unbemerkte Umwandlung wird durch das Beibehalten der achten Reihe ausgeschlossen. Die [frühere Begründung](../ChessBlackTen/SEARCH.md) beschreibt Außenmaterial, Umwandlungsfälle, freie Linien und die wiederholbaren Wartezüge.

Für erste Landungen im dritten Zug nutzen b5 und g5 auf einem Teil der zweiten Ziele die frühere Suche [edge3.cpp](../ChessBlackTen/search/edge3.cpp). Auf den anderen Zielen und für a5 und c5 läuft die Spezialisierung [deep.cpp](search/deep.cpp). Die halboffenen Intervalle stehen in [replay.sh](replay.sh). Für d5, e5, f5 und h5 gilt jeweils der volle Bereich von 0 bis 31 in `early.cpp`.

### Die beiden frühen Landungen

Unter den 88 unmittelbaren zweiten Landungen im dritten Zug gibt es fünf Paare mit vertauschter Reihenfolge und identischer Stellung. [bridges.py](search/bridges.py) prüft den Vergleich samt Rochaderechten, Zugrecht und en passant. Alle zehn Partieverläufe werden in den C++-Programmen berücksichtigt.

* Stehen nach 1.e3 oder 1.e4 die weiße Dame auf h5 und der Läufer auf a6 oder b5, reicht …Sf6. [pair.cpp](search/pair.cpp) versucht diesen Zug zuerst. Auch auf die fünf unmittelbaren zweiten Landungen nach einer ersten Landung auf h6 genügt …Sf6.
* Auf **1.e4 Sc6 2.Dh5 d6 3.e5** und **1.e4 Sc6 2.e5 d6 3.Dh5** spielt Schwarz **3…e6** mit dem Bauern. Damit steht auf der Diagonalen c4–f7 ein Hindernis. Das erklärt den Zug. Die Absicherung aller weißen Fortsetzungen leistet [duo.cpp](search/duo.cpp) mit vier verbleibenden Landungen und allen drei Schlägen. Die beiden weiteren Zugfolgen mit den Zielen h5 und e5 enden mit einem Damenzug. [queen.cpp](search/queen.cpp) prüft diese getrennt.

Bei einer zweiten Landung im vierten Zug kann die Stellung mit einer bereits geprüften Stellung übereinstimmen, in der die erste Landung erst im dritten Zug erfolgte. [transfer.cpp](search/transfer.cpp) prüft beide Farben, alle sechs Figurentypen, Rochaderechte, en passant und Schlagbudget. Schwarz ist jeweils am Zug, vier Landungen bleiben. Bereits eingetretene Remisbedingungen können den Schutz nur erleichtern, da keine Fortsetzung auf einem Remisanspruch beruht. Bei d5, e5 und h5 ergeben sich so 219 von 239, 219 von 229 und 603 von 801 Übereinstimmungen. Die übrigen Fälle erhalten eine eigene Vollbrettprüfung. Der Python-Lauf vergleicht dieselben Positionen unabhängig.

## Nur eine Landung bis einschließlich 4…Sf6

Ist Weiß bereits wieder vollständig unten, kann a6 ausgeblendet und die frühere [Prüfung mit freiem a6](../ChessBlackTen/search/pre.cpp) verwendet werden. Sonst befindet sich genau eine weiße Figur oben auf dem ersten Zielfeld. Nach …Sf6 bleiben fünf Landungen und drei Schläge.

* Auf a6, h6, a5, b5, c5 und g5 deckt dieselbe Prüfung mit dem jeweiligen Feld außerhalb des Bereichs alle Änderungen ab. Bei unverändertem Bereich folgt …Dd7 zu den beiden bereits geprüften Turmstellungen.
* Auf d5, e5 und f5 deckt [offset.cpp](../ChessBlackTen/search/offset.cpp) alle Änderungen außer b7 und e6 ab. Die Ausnahmen prüft [carry.cpp](search/carry.cpp) mit der tatsächlichen Stellung. Beim Warten gilt wieder …Dd7.
* Auf h5 prüft `carry.cpp` die Ziele a7, b7, f7, g7, h7, b6, e6 und f6 direkt. Die übrigen möglichen Ziele außer a5 und a6 deckt [h4upper.cpp](../ChessBlackTen/search/h4upper.cpp) ab. Auf a5 oder a6 liegt kein Schlag vor. Man blendet das neue Feld aus. Bei besetztem h5 hat man damit einen der in `pre.cpp` zugelassenen Eintritte auf h5, bei leerem h5 genügt …Dd7. Die [Typprüfung](../ChessBlackTen/search/audith4.py) begründet diesen Übergang.
* Bei einem fünften Zug nach unten folgt auf dem h5-Zweig …Dd7. Ist h5 leer, greift die frühere späte Verteidigung sogar mit einer zusätzlichen Landung. Sonst übernimmt [h5gate.cpp](../ChessBlackTen/search/h5gate.cpp) einschließlich …g6 bei unverändertem Bereich. Seine Ausnahme bei Läufer oder Dame auf h5 und 6.Sxe6 oder 6.Txe6 wurde hier für die eigenen Zugfolgen neu berechnet. In allen 904 Fällen reicht …Dxe6 mit der geprüften Fortsetzung.

| Verbliebene Figur | Direkt geprüfte fünfte Weißzüge | Weitere Sonderfälle im sechsten Zug |
| --- | ---: | ---: |
| [d5](logs/c27.log) | 2.044 | 0 |
| [e5](logs/c28.log) | 267 | 0 |
| [f5](logs/c29.log) | 1.377 | 0 |
| [h5](logs/c31.log) | 6.352 | 904 |

Die Sonderfälle im sechsten Zug folgen auf einen fünften Zug nach unten. Sie überschneiden sich mit keiner zweiten Landung im fünften Zug.

## Nachprüfung

Mit benachbarten Verzeichnissen unter `research` in diesem Ordner ausführen. Verwendet wurden C++17 und `chess==1.11.2`. Der schnelle Lauf benötigt Python ohne Optimierung, damit die Prüfbedingungen aktiv sind.

```bash
bash replay.sh --quick
bash replay.sh
```

Der kurze Lauf prüft die Prüfsummen, die verwendeten älteren Übergangstabellen und die neue Fallaufteilung. Der lange Lauf übersetzt die Programme und wiederholt die Schachsuche. Die Protokolle stammen aus erfolgreichen, teils getrennten Läufen. Das gemeinsame Skript bündelt diese Läufe, insbesondere die Teilgruppen von `pair.cpp` und die getrennt berechneten Zielgruppen nach einem Zwischenzug. Die Protokolle enthalten Summen und keine vollständigen Strategiebäume. Zur Überprüfung der Existenz der Antworten muss die Suche wiederholt werden. Die [älteren Rechnungen](../ChessBlackTen/replay.sh) haben einen eigenen Prüflauf.

Für eine Erweiterung auf vier Schläge müsste insbesondere dieselbe bis zum vierten Schlag gespielte Verteidigung den Schlag selbst und alle verbleibenden Landungen ohne weiteren Schlag überstehen. Nach vier Schlägen bleiben höchstens zwei Landungen übrig. Das folgt als Prüfauftrag aus `one_more` der früheren Lean-Datei. Ein späterer Wechsel zu einer Strategie, die andere frühere Züge verlangt hätte, genügt nicht.
