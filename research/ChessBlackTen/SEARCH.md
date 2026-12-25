# Beweisgang für sechs Landungen

## Gemeinsame Verteidigung

Eine Landung ist ein weißer Zug mit Ziel auf den Reihen 5 bis 8. Jeder dort ausgeführte Schlag verbraucht eine Landung und einen Schlag. Insbesondere zählt ein Schlag bei der sechsten Landung. Schwarz darf nach jedem beobachteten weißen Zug neu entscheiden. Alle nachfolgend zusammengesetzten Strategien spielen vor der ersten Landung dieselben Züge. Das gilt auch für die [Verteidigung für zwei beliebige Schläge](../ChessBlackNine/SEARCH.md), auf die wir in den noch offenen Fällen zurückgreifen.

Solange es keine Landung gibt, spielt Schwarz …Sc6, …d6, …Le6, …Sf6, …Dd7, anschließend im Wechsel …Tc8 und …Ta8. Diese Züge finden ganz in der schwarzen Hälfte statt. Der Aufbau schützt e8 gegen jede Außenbelegung. [arrive.hpp](search/arrive.hpp) stellt die beiden Turmstellungen her. Bei der ersten Landung wählt Schwarz die zuständige Teilstrategie. Die folgende Übersicht beschreibt, wie diese Auswahl ohne Kenntnis der Zukunft funktioniert. Die englische Notation in den Programmen verwendet N, B, R und Q für Springer, Läufer, Turm und Dame. Das interne Feld 0 ist a8, das Feld 31 ist h5.

## Was ein positiver Test besagt

Die Programme kombinieren zwei Arten von Aussagen.

* Auf dem vollständigen Brett erzeugt [rules.hpp](../ChessBlackFive/search/rules.hpp) Zugkandidaten einschließlich Rochaden, en passant und Umwandlungen. Nach der Ausführung wird Schach gegen die ziehende Seite ausgeschlossen. Solange die Verteidigung nachgewiesen werden muss, ist über Weißzüge universell und über Schwarzantworten existenziell zu quantifizieren. Auf eine letzte Landung muss Schwarz noch ein Schach abwehren können. Ein Ende der Partie ohne schwarzes Matt ist zulässig. Die Suche braucht keinen Anspruch auf Remis und darf zusätzliche Züge nach einem Remis untersuchen.
* Die lokale Aussage gilt für alle Außenbelegungen, die mit dem gespeicherten Zustand vereinbar sind. Sie setzt einen Bereich innerhalb der oberen 32 Felder voraus, in dem **alle** schwarzen Figuren stehen. Unbekannte Felder sind für schwarze Wege gesperrt. Auf einer freien Angriffslinie kann bereits das erste unbekannte Feld einen weißen Angreifer enthalten. Der Übergang lässt kein offenes schwarzes en passant zu. Beim gesonderten schwarzen Doppelschritt b7–b5 ist der Bereich vollständig, der Weg frei und keine weiße Figur auf Reihe 5.

Der [frühere Beweisgang](../ChessBlackNine/SEARCH.md) erläutert die gemeinsamen Hilfsprogramme. Hier werden vor allem [alert3.hpp](search/alert3.hpp), [strike.hpp](search/strike.hpp) und [x.hpp](../ChessBlackNine/search/x.hpp) verwendet. Die beiden Materialprüfungen wählen teilweise unterschiedliche schwarze Kandidaten. Ein verworfener Kandidat liefert keinen Schluss auf die Existenz eines weißen Gewinns.

Nach der ersten Landung bleiben fünf Landungen und je nach Schlag zwei oder drei Schläge. Bei einer **Änderung im Bereich** betrachtet `phase` Eintritte von außen, Versetzungen einschließlich der frei werdenden Linien und Austritte. Eine neue Figur oder eine Versetzung mit Ziel im Bereich verbraucht eine Landung. Ein Austritt verringert die Zahl gespeicherter weißer Figuren. Wenn im Bereich kein Weißer steht, sind nur Eintritte möglich. In diesem Fall darf eine vom Figurentyp unabhängige Antwort alle Eintritte auf ein Zielfeld zugleich behandeln.

Bei **unveränderter Belegung** braucht man zusätzlich eine Fortsetzung. Dafür dient entweder ein ausdrücklich angegebener Aufbauzug oder `hold`. Letzteres prüft etwa, dass Schwarz eine erfasste weiße Figur gefahrlos nehmen oder zu einer zweiten Stellung wechseln kann, in der alle Änderungen ebenfalls abgedeckt sind und ein Rückweg besteht. Damit ist eine unbegrenzte Folge unveränderter Stellungen erlaubt. Außerhalb dieser Wiederholung sinkt die Zahl verbleibender lokaler Landungen oder bei gleicher Zahl die der erfassten weißen Figuren.

Ein aus dem Bereich entferntes Feld kann auf dem wirklichen Brett weiterhin besetzt sein. Weiß erhält dafür einen entsprechend größeren äußeren Figurenvorrat. Eine reale Landung auf einem solchen Feld kann lokal ungezählt bleiben. Der in der Rechnung verbleibende Vorrat an Landungen ist somit eine Obergrenze. Ein Schlag auf eine schwarze Figur kann niemals auf diese Weise verschwinden.

Die Materialprüfung zählt außen höchstens eine Dame, zwei Springer, zwei Türme und je einen Läufer jeder Feldfarbe. Auch die Rückgabe verlorener Figuren an den äußeren Vorrat ist als Überschätzung zulässig, solange der Bestand zusammen mit den gespeicherten Figuren die tatsächlich möglichen Angriffe abdeckt. Bauern und Könige werden zahlenmäßig nicht eingeschränkt. Kein Feld der achten Reihe wird in der Materialprüfung vergessen. Bei einer Umwandlung wird entweder unmittelbar Matt ausgeschlossen oder nach einem schwarzen Schlag an eine materialunabhängige Prüfung übergeben. Vollbrettfortsetzungen, die eine Umwandlung vor ihrer Materialübergabe nicht behandeln können, verwerfen den Versuch. Die [Flucht über d7 oder f7](../ChessBlackSeven/lean/Bishop.lean) setzt den vollständigen Bereich, fehlende Außendame und blockierte senkrechte Linien voraus.

Die Schlüssel vergleichen die vollständige schwarze Aufstellung und den Bereich. Der Materialcode enthält den äußeren Bestand und bis zu zwei weiße Figuren in Ziffern zur Basis 193. Der Zusatz `14 * quota + 2 * d + phase` liegt für die benutzten Werte zwischen 2 und 55. Unterschiedliche Bestände mit Abstand 56 bleiben unterscheidbar. Nicht darstellbare Belegungen werden direkt behandelt. Ein Hashwert genügt nie als Identitätsnachweis.

## Erste Landung ab Zug sechs

[Die geometrische Kontrolle](search/auditlate.py) erzeugt je Turmstellung eine Obermenge von 84 möglichen Paaren aus Figur und Ziel. Je 26 sind Schläge und 58 sind ruhige Ankünfte. Beide [Prüfungen](logs/late-audit.log) sind vollständig.

| Erstes Ziel | Fortsetzung |
| --- | --- |
| a7, c6, d6, g7, h7 | Die frühere [Dreischlagprüfung](../ChessBlackNine/search/three.cpp) erfasst diese Schläge in beiden Turmstellungen. |
| b7 | …Tb8 mit der weißen Figur auf b7. Beide Turmstellungen fallen zusammen. |
| e6, f6 | …fxe6 bzw. …exf6 mit zwei weiteren möglichen Schlägen. |
| b6, g6, h6 | …cxb6, …hxg6 bzw. …gxh6 mit drei möglichen Schlägen. |
| a6 und a5 bis g5 | Das Zielfeld wird aus dem Bereich genommen. Schwarz wechselt die Turmstellung. |
| h5 | Zunächst …g6, dann bei Bedarf das Turmpendel. Das Feld h5 liegt außerhalb des Bereichs. |

[hit.cpp](search/hit.cpp), [quiet3.cpp](search/quiet3.cpp) und [omitted.cpp](search/omitted.cpp) prüfen die Fortsetzungen. Auf h6 funktioniert zusätzlich das Weglassen des Felds ohne Schlag. Dieser [zweite Nachweis](logs/late-alt23.log) wird bereits in früheren Zügen gebraucht.

## Erste Landung im fünften oder vierten Zug ohne Schlag

Im fünften Zug führt …Dd7 auf a6, h6 und a5 bis g5 unmittelbar zu einer geprüften Stellung mit Ta8 und ausgelassenem Zielfeld. Auf b6 und g6 nimmt Schwarz zuerst mit dem c- bzw. h-Bauern. [gate.cpp](search/gate.cpp) prüft alle Änderungen, bis …Dd7 bei unverändertem Bereich die passende spätere Stellung erreicht.

Auf **5.h5** im Sinne eines beliebigen ersten Zuges nach h5 folgt …Dd7. [h5gate.cpp](search/h5gate.cpp) behandelt Veränderungen außerhalb von h5 mit Ausnahme des Ziels e6. Bei ausbleibender Veränderung folgt …g6. Bei einem Schlag auf e6 bleibt der genaue Typ auf h5 bekannt. Für Läufer oder Dame auf h5 und Springer oder Turm auf e6 übernimmt [h5concrete.cpp](search/h5concrete.cpp) die konkrete Prüfung. Von 89.735 Zugfolgen führen 28 mit Läufer und 1.012 mit Dame zu 6.Sxe6. Ein entsprechender Turmschlag kommt nicht vor. Nach 6…Dxe6 werden alle 43.608 weißen Antworten geprüft. 32 benötigen eine weitere konkrete Runde.

Für die erste ruhige Landung im **vierten Zug** gibt es vier Gruppen.

1. Auf a6, h6, a5, b5, c5 und g5 spielt Schwarz …Sf6. [pre.cpp](search/pre.cpp) prüft alle Änderungen bei ausgelassenem Zielfeld. Bei unveränderter Belegung folgt …Dd7.
2. Auf d5, e5 und f5 gilt dasselbe mit zwei Ausnahmen. [offset.cpp](search/offset.cpp) trennt die nächsten weißen Ziele b7 und e6 ab. Die sechs Durchläufe von [exact4.cpp](search/exact4.cpp) prüfen dafür insgesamt 3.740 legale Zugfolgen einzeln. Es bleiben nach diesen Schlägen vier Landungen mit zwei zulässigen Schlägen. [total.py](search/total.py) erzeugt die sechs Fallzahlen unabhängig.
3. Auf b6, g6 und f6 spielt Schwarz …cxb6, …hxg6 bzw. …Sxf6. [side4.cpp](search/side4.cpp) erfasst 1.025 Erstlandungen und 1.882 unmittelbare zweite Landungen. Die 22.281 übrigen fünften Weißzüge führen über …Sf6 zur Prüfung von b6 oder g6 im fünften Zug oder über …Dd7 zur vollständigen späten Stellung. Im letzten Fall wird sogar eine zusätzliche Landung zugelassen.
4. Auf h5 folgt …Sf6. [h4wait.cpp](search/h4wait.cpp) prüft bei Rückzug und bei unveränderter Belegung …Dd7. Nach Rückzug gilt die volle späte Prüfung. Bei Verbleib auf h5 gilt die Prüfung des fünften Zugs mit einer eigenen konkreten Nachprüfung der 6 + 531 Ausnahmen auf e6. Für die 32.576 sofortigen zweiten Landungen kontrolliert [audith4.py](search/audith4.py) die Aufteilung aller 20 Ziele auf [h4list.cpp](search/h4list.cpp), [h4upper.cpp](search/h4upper.cpp), die vier Vollbrettprüfungen und zwei Übergänge zu `pre.cpp`. Bei 5.a5 oder 5.a6 als Ziel kann jeweils das neue Feld ausgelassen werden. Bleibt h5 besetzt, entspricht dies einem zulässigen Eintritt auf h5 in die Prüfung mit ausgelassenem a5 bzw. a6. Ist h5 frei, genügt …Dd7.

## Die erste Landung schlägt

Im fünften Zug erledigt [three.cpp](../ChessBlackNine/search/three.cpp) die Ziele a7, d6 und h7. Die übrigen Erstschläge des vierten und fünften Zugs teilen sich wie folgt auf.

* [midblock.cpp](search/midblock.cpp) prüft die Rückschläge …Txa7, …Dxe7, …Lxg7, …Txh7, …cxd6, …bxc6 und …exf6 in den jeweils einschlägigen Phasen. Ein Aufbauzug darf nur bei einem passenden weißen Zwischenzug folgen. Jede vorzeitige zweite Landung wird vor dem Aufbauzug geprüft.
* Auf b7 folgt …Tb8. [midb.cpp](search/midb.cpp) unterscheidet den Verbleib, die Versetzung und den Rückzug der weißen Figur. [midline.cpp](search/midline.cpp) behandelt insbesondere die 109 Fälle mit 5.Dxc6+ und einen mit 5.h5.
* Auf e6 folgt …fxe6. [midpool.cpp](search/midpool.cpp) vereinigt die 19.606 Erstschläge beider Zugnummern. Bei 924 sofortigen zweiten Landungen im fünften Zug übernehmen [midinstant.cpp](search/midinstant.cpp) und für 16 Fälle nach 4.Sxe6 fxe6 5.Dh5+ g6 zusätzlich `midline.cpp`. Die Prüfung der sechsten Weißzüge erfasst 83.368 zweite Landungen und 691.805 Züge außerhalb der oberen Hälfte.
* Auf 4.Dxf7+ oder 4.Txf7 folgt …Lxf7. [f7.cpp](search/f7.cpp) behandelt 121 Damen- und zwei Turmzüge, danach bei Zwischenzügen …Sf6 und …e6. [specific.cpp](search/specific.cpp) prüft die vier Fälle mit 5.Lxf7+, die drei mit 6.Sxf6+ und nach dem Turmschlag je einen mit 5.a5 bzw. 5.h5. [countmid.py](search/countmid.py) und [total.py](search/total.py) prüfen die Fallzahlen.

Im dritten Zug gibt es **32 Erstschläge**. [strike.cpp](search/strike.cpp) erledigt 27 davon. Bei den übrigen zwei Läufer- und drei Damenschlägen auf f7 nimmt der König. Bei ausbleibender zweiter Landung folgen …Ke8, …Sf6 und …Le6. [fhold.cpp](search/fhold.cpp) prüft dann die Fortsetzung mit fünf Landungen und zwei Schlägen. [fseven.cpp](search/fseven.cpp) erfasst die früheren zweiten Landungen auf dem vollständigen Brett. Die 41 zweiten Landungen einer Dame auf h5 im vierten oder fünften Zug nach 3.Lxf7+ bilden einen eigenen Durchlauf. Die übrigen beiden Rechnungen wurden unmittelbar vor dem ersten 6.Sxf6+ geteilt. Nur erfolgreiche lokale Aussagen mit demselben schwarzen Aufbau, Außenvorrat, weißer Figur, Ziel und Restbudget wurden übernommen. Konkrete Fortsetzungen müssen für jede Zugfolge geprüft werden. Der gemeinsame Quelltext wiederholt die beiden Teile nacheinander. [strikecheck.py](search/strikecheck.py) vergleicht alle Gruppen mit einer unabhängigen Generierung der legalen Züge.

Es gibt keine Erstschläge im ersten oder zweiten Zug. Damit umfassen die obigen und die späten Fälle sämtliche Erstschläge. In allen diesen Fällen darf Weiß unter den nächsten fünf Landungen noch zweimal schlagen.


## Erste Landung im dritten Zug ohne Schlag

Im dritten Zug bleiben außer den Schlägen genau 183 Ankünfte auf den Reihen 6 bis 8. Alle 183 sind erfasst.

* [side3.cpp](search/side3.cpp) erfasst die 29 Zugfolgen nach b6, e6, f6, g6 und d7. Die ersten schwarzen Antworten sind …cxb6, …Lxe6, …Sxf6, …hxg6 bzw. …Lxd7. Auf b6 und g6 führen zwei Zwischenzüge über …Le6 und …Sf6 zur Prüfung von [gate.cpp](search/gate.cpp). Auf e6 bzw. f6 wird bei Gelegenheit der jeweils andere Leichtfigurenzug nachgeholt, dann …Dd7. Auf d7 zieht der Läufer bei einem Zwischenzug von d7 nach e6, danach folgen gegebenenfalls …Sf6 und …Dd7. In diesen letzten drei Fällen ist bei unverändertem weißem Bereich die späte Stellung erreicht. Bis dahin auftretende zweite Landungen erfasst die Suche zuvor. [count3.py](search/count3.py) zählt 6.229 zweite Landungen und 52.233 Zwischenzüge, über die jeweiligen Aufbaustufen summiert.
* [edge3.cpp](search/edge3.cpp) erfasst die 80 Ankünfte auf a6 und die 74 auf h6. Schwarz spielt …Le6. Bei einem vierten weißen Zug in die untere Hälfte, einschließlich des Rückzugs der ersten Figur, führt …Sf6 zu der entsprechenden Prüfung in [pre.cpp](search/pre.cpp). Bei einer zweiten Landung bleibt die tatsächliche Stellung verfügbar. Die Prüfung umfasst 617 solche Landungen und 4.289 weiße Zwischenzüge. [edgecount.py](search/edgecount.py) kontrolliert die fünf disjunkten Zielintervalle der beiden Durchläufe. Bei einem zweiten Ziel h5 hilft unter anderem ein sofortiger Schlag der ersten Figur durch …bxa6 oder …Sxh6.

## Genaue Restaufgabe

[frontier.py](search/frontier.py) erzeugt die ersten beiden möglichen Landungsrunden ab der Grundstellung. Nach Abzug der geprüften Gruppen bleiben [815 Zugfolgen](logs/remaining.log). Jede Zeile enthält die Züge bis einschließlich der ersten Landung, mit Schwarz am Zug. Der konkrete Beweisauftrag ist jeweils `Holds 5 3` ab dieser Partiegeschichte. Eine Lösung aller 815 Aufgaben zusammen mit den obigen Fällen würde die Dreischlagaussage für diesen Aufbau schließen. Ein Scheitern des Aufbaus wäre für eine Widerlegung der allgemeinen Aussage unzureichend, da Schwarz auch vorher anders spielen könnte.

Die Fallzahlen für den dritten Zug lassen sich als 32 Schläge, 183 ruhige Landungen ab Reihe 6 und 791 ruhige Landungen auf Reihe 5 aufschlüsseln. Bei letzteren entfallen 190 auf b5 und 184 auf g5. Zum Weiterarbeiten bieten sich diese beiden Ziele an. Beim Versuch, …Le6 mit …Sf6 zu verbinden, blieben unter anderem unmittelbare zweite Landungen auf h5 ungesichert. Auch wenn eine stärkere Verteidigung für viele zweite Züge gelingt, darf ein früherer schwarzer Zug nicht nachträglich anhand des künftigen weißen Angriffs ausgewählt werden.
