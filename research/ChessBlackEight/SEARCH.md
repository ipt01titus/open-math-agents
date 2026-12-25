# Wie die Prüfung sechs Landungen abdeckt

## Spielregeln und Beweisziel

Die Programme verwenden [rules.hpp](../ChessBlackFive/search/rules.hpp) für das vollständige Brett sowie [fastlocal.hpp](../ChessBlackFive/search/fastlocal.hpp), [fast.hpp](../ChessBlackFive/search/fast.hpp) und [keep.hpp](../ChessBlackFive/search/keep.hpp) für lokale Verteidigungen. In der C++-Darstellung liegt a8 auf Bit 0. Die schwarzen Figuren gehören zu Seite 0. Die Spiegelung der Reihen gilt auch für interne Fehlerausgaben. Die hier gespeicherten Ergebnislisten geben die üblichen Schachfelder an.

Der vollständige Zugerzeuger prüft die Figurenbewegung einschließlich Doppelschritt, en passant, Rochade und Umwandlung. Der Test auf eigenes Schach folgt nach dem Zug. Die Suche verlangt alle legalen weißen Züge innerhalb der jeweiligen Schranke und je eine legale schwarze Antwort. Sie darf nur einen Teil der schwarzen Möglichkeiten versuchen. Ein erfolgloser Versuch beweist deshalb keinen weißen Gewinn. Auf der letzten Landung genügt die Feststellung, dass der schwarze König nicht im Schach steht oder mindestens eine legale Abwehr hat. Eine noch laufende Stellung erlaubt dann auch den in der Lean-Definition verlangten Antwortzug.

Die Verteidigung benötigt keine Remisreklamation. Die Suche darf nach einem erzwungenen Remis weiterprüfen. Kürzt man die Verläufe wieder beim regelgemäßen Ende, bleibt jede erforderliche Stellung abgedeckt. Im Mattbeispiel ist die umgekehrte Richtung wichtig. [ExampleSix.lean](lean/ExampleSix.lean) schließt dort vorherige Partieenden und mögliche Remisreklamationen ausdrücklich aus.

## Vollständigkeit bis zur ersten Landung

Weiß kann im ersten Zug höchstens Reihe 4 erreichen. Vor der ersten Landung befinden sich alle weißen Figuren auf den Reihen 1 bis 4. Die schwarze Folge Sc6, d6, Le6, Sf6, Dd7 und das Turmpendel werden nur nach Zügen ohne Landung fortgesetzt. Jede Zwischenstellung schützt den schwarzen König gegen sämtliche Außenangriffe. Für Ta8–c8 und zurück sind beide Zugwege geprüft.

| Erste Landung im weißen Zug | Prüfeinheit | Ruhig | Schlag ohne Anrechnung | Angerechneter Schlag |
| --- | --- | ---: | ---: | ---: |
| 2 | konkrete Zugfolgen | 24 | 0 | 0 |
| 3 | konkrete Zugfolgen | 974 | 27 | 5 |
| 4 | Figur und Ziel | 63 | 21 | 6 |
| 5 | Figur und Ziel | 58 | 22 | 4 |
| ab 6 mit Ta8 | Figur und Ziel | 58 | 26 | 0 |
| ab 6 mit Tc8 | Figur und Ziel | 58 | 26 | 0 |

Die letzten beiden Zeilen benutzen die stärkere Regel mit freier erster und letzter Landung. [check.py](search/check.py) berechnet die Anzahlen der Eröffnungsfolgen und der geometrischen Möglichkeiten unabhängig mit python-chess 1.11.2. Für Letztere setzt das Programm jede weiße Figur einzeln auf alle möglichen äußeren Startfelder und sammelt die unterschiedlichen Paare aus Figur und Ziel. Es lässt unbekannte Blockaden und Fesselungen weg. Die resultierende Obermenge genügt. Die unabhängige Prüfung bildet die tieferen Suchbäume der C++-Programme nicht nach.

[opening.cpp](search/opening.cpp) verfolgt die frühe erste Landung ab der Grundstellung. Schwarz darf zunächst noch mehrere Züge auf dem vollständigen Brett antworten. Die begrenzte Tiefe dient allein der Suche nach einem Übergang in eine lokale Verteidigung. Wenn sie aufgebraucht ist und keine lokale Verteidigung vorliegt, scheitert der Versuch. Ein Übergang erfordert alle schwarzen Figuren in der oberen Hälfte und kein en-passant-Ziel. Die Programmaufrufe laufen getrennt, sodass verschiedene Zählregeln keinen Zwischenspeicher teilen.

## Lokale Verteidigung und Schlaggrenze

Ein lokaler Zustand enthält alle schwarzen Figuren, ein Gebiet innerhalb der oberen Hälfte, die dort noch erfassten weißen Figuren und die Zähler. Alle schwarzen Figuren bleiben im Gebiet. Entfernt die Suche ein weiß besetztes Feld aus dem Gebiet, behandelt sie dieses Feld fortan wie den übrigen unbekannten Außenbereich. Keine Schachfigur verschwindet dadurch vom echten Brett. Für schwarze Wege gelten alle unbekannten Felder als gesperrt. Für weiße Angriffe kann schon das erste äußere Feld auf einer freien Linie einen Angreifer enthalten.

Es gibt drei Arten weißer Züge.

1. **Eintritt oder Versetzung im Gebiet.** Die Suche prüft die erreichbaren Ziele für jede mögliche Figurenart. Kann Schwarz den Angreifer unabhängig von dessen Typ sicher schlagen, genügt diese eine Antwort. Ein weißer König kann ein derart angegriffenes Feld nicht legal betreten. Ansonsten wird die Figurenart berücksichtigt oder das Feld aus dem Gebiet entfernt. Für eine Umwandlung sind alle vier neuen Figuren möglich.
2. **Austritt einer erfassten Figur.** Der Test berücksichtigt die frei werdenden Linien und eine mögliche Abwehr. Die lokale Zahl verbleibender Landungen bleibt dabei unverändert. Ein weißer Bauer kann nur auf ein freies, entferntes Feld vorwärts austreten. Es gibt außerhalb keine schwarze Figur zum Schlagen.
3. **Unveränderte lokale Belegung.** Der König ist gegen jede zugelassene Außenbelegung gesichert. Schwarz hat entweder eine geprüfte Antwort, die eine erfasste Figur schlägt, oder zwei durch einen reversiblen stillen Zug verbundene Stellungen. Jede der beiden muss den Test gegen alle lokalen Änderungen bestehen. So sind beliebig viele Zwischenzüge abgedeckt. Tritt eine Figur aus, wird die dafür vorgesehene Abwehr benutzt.

Diese Fälle ergeben eine Invariante. Jeder Eintritt verbraucht eine lokale Landung. Die übrigen Übergänge verringern die Zahl erfasster weißer Figuren oder benutzen die geprüfte Pendelbewegung. Zwischenspeicher erfordern die Gleichheit der schwarzen Belegung, des Gebiets und der jeweils maßgeblichen Zustandsdaten. Die vollständige Suche vergleicht bei einem Treffer zusätzlich das ganze Brett und die Zähler. Unvollständige Informationen zur Zugreihenfolge dienen nur als Vorschläge.

**Zähler.** Es können echte Landungen auf entfernten Feldern ungezählt bleiben. Die lokale Zahl verbleibender Landungen ist also mindestens so groß wie die echte. Im lokalen Teil kann kein Schlag auf eine schwarze Figur außerhalb des Gebiets erfolgen. En passant wird ausgeschlossen. [band.hpp](search/band.hpp) darf deshalb die Suche unmittelbar vor einem nicht mehr bezahlbaren Schlag abschneiden, wenn auch auf der sechsten Landung jeder Schlag zählt. [middle.cpp](search/middle.cpp) gibt für die erste Landung genau dann eine zusätzliche Einheit, wenn sie außerhalb von e6 und f7 schlägt.

**Freie letzte Landung.** Wenn der letzte Schlag frei ist, könnte die echte sechste Landung schon bei mehr als einer verbleibenden lokalen Landung erfolgen. [strip.hpp](search/strip.hpp) prüft daher in jeder solchen Lage, an beiden Pendelstellungen und auch mit einer erfassten Figur über `one` den unmittelbaren Mattausschluss für jeden nächsten Zug. Das gilt auch bei aufgebrauchtem Schlagbudget. Erst dann darf die weitere Suche nach einem zusätzlichen Schlag entfallen. Hält das lokale Gebiet unverändert alle 32 Felder, stimmen die Zähler genau überein.

## Erweiterungen der gemeinsamen Verteidigung

* Der Zusatzlauf von [opening.cpp](search/opening.cpp) mit `other` erfasst im zweiten Zug alle 22 Folgen ohne Damenlandung. Die übrigen beiden Anfänge 1.e4 Sc6 2.Dh5 und 1.e3 Sc6 2.Dh5 sind im allgemeinen Lauf mit Anrechnung der sechsten Landung enthalten. Der experimentelle Parameter `queen` versucht die stärkere Aussage für diese beiden Anfänge. Dazu liegt kein erfolgreicher Nachweis vor.
* [early.cpp](search/early.cpp) behandelt zusätzliche Schläge im vierten und fünften Zug. Für die ersten Schläge auf g7 und d6 im vierten Zug nimmt Schwarz mit dem Läufer von f8 bzw. der Dame von d8 zurück. Unter 233 bzw. 308 Eröffnungsfolgen ist unmittelbar danach kein weißes Dxf7 möglich. C++ und Python prüfen diese Ausnahme auf dem vollständigen Brett. Die Ausnahme gilt nur für den unmittelbar folgenden weißen Zug.
* [extension.cpp](search/extension.cpp) behandelt ergänzend 39 ruhige Paare im vierten Zug und im fünften Zug sämtliche 58 ruhigen Paare sowie die vier Schläge auf e6 mit Anrechnung. Zusammen mit den 22 übrigen Schlagpaaren aus dem fünften Zug gilt die freie sechste Landung dann für alle 84 Paare. [late.cpp](search/late.cpp) prüft alle 84 Möglichkeiten in jeder der beiden späteren Turmstellungen.
* [queen.cpp](search/queen.cpp) prüft die 33 aufgeführten Fälle nach dem vollständigen Aufbau. Die weiße Dame wird unmittelbar geschlagen. [queen.hpp](search/queen.hpp) prüft die fünf weiteren Landungen ohne Schlaggrenze. Jedes Ergebnis erfordert, dass die schwarze Ausgangsfigur das Ziel erreichen kann und dass der schwarze König nach dem Schlag sicher ist. [check.py](search/check.py) prüft die Geometrie, Eindeutigkeit und Legalität der Rückschläge auf dem lokal besetzten Brett und spielt die PGN-Partie nach.

## Material und Umwandlung

Die Damenprüfung zählt die von außen noch verfügbaren weißen Springer, Türme, beide Läuferfarben und die Dame mit Stellenwerten 1, 4, 16, 32 und 64. Eintritt vermindert die entsprechende Zahl, Austritt oder Entfernen eines besetzten Feldes erhöht sie. Ein schwarzer Schlag auf die Figur erhöht sie nicht. Die Reserve ist eine Obergrenze. Bauern und Könige sind außen zahlenmäßig unbeschränkt. Die Prüfziffer für den Zwischenspeicher unterscheidet die übrigen Landungen, die Phase, die verfügbaren Figuren und bis zu zwei erfasste weiße Figuren. Bei mehr Figuren unterbleibt diese Speicherung.

Nach der ersten Damenlandung sind vier weitere Bauernlandungen nötig, um eine neue Figur zu erhalten. Daher kann die erste Umwandlung frühestens bei der fünften erfolgen. In diesem Fall muss ihr Zielfeld weiter zum Gebiet gehören. Ein zuvor aus dem Gebiet entferntes Feld auf Reihe 8 hätte eine weitere frühere Landung erfordert. Die Suche verlangt dann nach dem schwarzen Zug eine unabhängige, für beliebiges Außenmaterial gültige Verteidigung der letzten Landung durch `Known::keep` oder `Known::final`. Die Prüfung einer Umwandlung auf der sechsten Landung endet mit dem unmittelbaren Matttest. Eine nicht erfasste Umwandlung auf einem zuvor entfernten Feld ist frühestens auf der sechsten möglich. `safe` schließt hierfür selbst ohne Materialreserve jeden Außenangriff von Reihe 8 aus, auch nach einem Austritt.

Bei vollständigem Gebiet kann der Matttest außerdem die [Fluchtregel](../ChessBlackSeven/lean/Bishop.lean) anwenden. Alle notwendigen Sperren und Angriffe auf d7 und f7 werden nach dem jeweiligen Königszug ausgewertet. Fehlt die weiße Außendame und gibt es höchstens einen weißfeldrigen Außenläufer, kann dieser nur eine der beiden Fluchten verhindern. Eine gerade neu entstandene Figur steht auf Reihe 8 und wird intern erfasst. Eine frühere Umwandlung führt bereits in die unabhängige Schlussprüfung.

[advanced.cpp](search/advanced.cpp) und [advanced.hpp](search/advanced.hpp) verwenden separat alle 32 Felder ohne Verkleinerung. Bis einschließlich zum vierten weißen Zug zählen sie 24, 1.006 und 32.221 Eröffnungsfolgen mit erster Landung im zweiten, dritten bzw. vierten Zug. Danach genügen die drei lokalen Phasen. Ein von außen eintretender Bauer erreicht zunächst nur Reihe 5. Die Suche verwirft jede Verteidigung, die eine weiße Umwandlung vor der sechsten Landung oder einen weißen Bauern auf Reihe 7 bis einschließlich der vierten zulässt. Nach vier und fünf Landungen darf sie erst nach einem Matttest enden, wenn kein Bauer nahe genug zur Umwandlung steht. Bei beiden materialabhängigen Suchen ist b7–b5 nur im vollständigen Gebiet mit freien Feldern b6 und b5 und ohne weiße Figur auf Reihe 5 erlaubt. Damit gibt es kein en passant.

## Reichweite

Die Prüfung zeigt hinreichende schwarze Antworten. Eine nicht bestandene lokale Prüfung kann auch auf einer unerreichbaren Außenbelegung beruhen. Die [Lean-Reduktion](lean/Cut.lean) verlangt für den unbedingten Satz eine für alle Überschreitungen geeignete gemeinsame Tabelle. Aus einem Fehlschlag für eine konkrete Tabelle folgt kein Widerspruch zu diesem Existenzsatz.
