# Beweisgang und Grenzen der Schachprüfung

## Invariante

Am Zug ist Weiß. Schwarz braucht Schutz für die nächsten `d` Landungen, davon höchstens `n` Schläge. Anfangs ist `d = 6` und `n = 2`. Bei einem Schlag verringert sich auch `n`, selbst wenn die angegriffene Figur sofort zurückschlägt oder wenn es die sechste Landung ist. Ein Rückzug auf die Reihen 1 bis 4 kostet keine Landung. Eine Versetzung innerhalb der Reihen 5 bis 8 kostet eine. Beim dritten Schlag endet die Beweispflicht **vor** diesem Zug.

Auf dem vollständigen Brett berechnet [rules.hpp](../ChessBlackFive/search/rules.hpp) Kandidaten einschließlich Rochade, en passant und Umwandlungen. Nach jedem Zug wird Schach gegen die eigene Seite ausgeschlossen. Die Suche verlangt auf jeden zulässigen weißen Zug eine legale schwarze Fortsetzung. Auf der letzten Landung reicht es, dass Schwarz nicht im Schach steht oder einen legalen Ausweg hat. In einer noch laufenden Partie gibt es dann einen legalen Antwortzug. Bei einem regulären Ende entfällt die Fortsetzung. Die Suche nimmt keine Remisreklamation in Anspruch und kann über ein regelgemäßes Remis hinaus prüfen. Beim Beschränken auf echte Partieverläufe werden diese zusätzlichen Pflichten hinfällig.

## Lokale Prüfung

Für die lokale Prüfung wird ein Gebiet innerhalb der oberen 32 Felder gewählt, das alle schwarzen Figuren enthält. Bit 0 ist a8. Die Grundoperationen sind in [fastlocal.hpp](../ChessBlackFive/search/fastlocal.hpp), [fast.hpp](../ChessBlackFive/search/fast.hpp) und [keep.hpp](../ChessBlackFive/search/keep.hpp) definiert. [ext.hpp](search/ext.hpp) und [x.hpp](search/x.hpp) führen beide Zähler mit. Bei der zweiten Fassung kann eine einzelne weiße Figur auch bei vier verbleibenden Landungen genauer verfolgt werden.

Ein lokaler Zustand ist eine Zusicherung für **alle** dazu passenden Belegungen außerhalb des Gebiets. Ein unbekanntes Feld ist für schwarze Wege gesperrt. Für weiße Angriffe kann bereits das erste unbekannte Feld einer offenen Linie einen Angreifer enthalten. Falls ein weiß besetztes Feld aus dem Gebiet entfernt wird, bleibt die Figur auf dem echten Brett. Ihr Feld ist jetzt Teil des unbekannten Bereichs. Dort kann eine weitere Landung ungezählt bleiben. Der lokale Restzähler ist daher eine Obergrenze für den wirklichen Rest. Es kann kein Schlag auf eine schwarze Figur übersehen werden, denn Schwarz bleibt vollständig im Gebiet. Bei der Übergabe ist kein en passant offen. Lokale schwarze Züge sind gewöhnliche Züge oder der gesondert geprüfte Doppelschritt b7–b5 bei freiem Weg, vollständigem Gebiet und ohne weiße Figur auf Reihe 5.

Der Induktionsschritt unterscheidet drei Fälle.

1. **Eintritt oder Versetzung.** Die Suche untersucht jede erreichbare Kombination aus Ziel und Figur, gegebenenfalls alle vier Umwandlungen. Steht ein von der Figurenart unabhängiger Rückschlag zur Verfügung, kann dieser alle Fälle zusammen erledigen. Ein weißer König kann ein schwarz angegriffenes Feld nicht legal betreten. Die Prüfung umfasst die frei werdenden Linien nach einer Versetzung. Bei letzter Landung wird Matt ausgeschlossen. Sonst wird eine schwarze Antwort verlangt, die wieder einen geschützten Zustand mit einer Landung weniger herstellt.
2. **Austritt.** Die Figur gibt ihr Feld frei. Der Königsschutz und die Antwort werden für die neue Belegung geprüft. Die Anzahl erfasster weißer Figuren sinkt. Der lokale Landungszähler bleibt unverändert.
3. **Unveränderte Belegung.** Der König ist gegen jede zugelassene Außenbelegung geschützt. Schwarz kann eine erfasste weiße Figur sicher nehmen oder zwischen zwei durch einen reversiblen stillen Zug verbundenen Stellungen wechseln. Beide Enden der Pendelbewegung müssen alle lokalen Änderungen bestehen. Jeder unveränderte Zug erlaubt daher eine weitere Wiederholung dieser Verteidigung.

Damit sind beliebig lange Wartephasen erfasst. Abgesehen von der geprüften Pendelbewegung sinkt die Zahl verbleibender lokaler Landungen oder bei gleicher Zahl die der erfassten weißen Figuren. Auf der letzten Landung muss ein neu eintretender Angreifer selbst Schach geben, wenn es zuvor gegen alle Außenbelegungen sicher war. Der frei werdende äußere Ausgangspunkt war für eine mögliche Angriffslinie schon als frei behandelt. Versetzungen und Austritte werden gesondert behandelt.

[In der Materialprüfung](search/inventory.hpp) werden die äußeren Vorräte an Dame, beiden Türmen, beiden Springern und je einem Läufer jeder Feldfarbe als Obergrenzen geführt. Bauern und Könige werden zahlenmäßig nicht beschränkt. Ein Eintritt reduziert den Vorrat, ein Austritt oder das Entfernen eines besetzten Felds aus dem Gebiet erhöht ihn. Eine von Schwarz geschlagene Figur kehrt nicht in den Vorrat zurück. In diesem Teil wird **kein Feld der achten Reihe vergessen**. Eine Umwandlung wird daher erfasst. Auf der letzten Landung wird die entstandene Figur direkt geprüft. Bei einer früheren Umwandlung verlangt das Programm einen schwarzen Schlag mit Übergang in eine materialunabhängige Verteidigung. Es entfernt dafür alle verbliebenen weißen Figuren samt ihren Feldern aus dem lokalen Gebiet. Ab diesem Übergang darf das Außenmaterial beliebig sein.

Die [Fluchtregel über d7 oder f7](../ChessBlackSeven/lean/Bishop.lean) wird nur im vollständigen Gebiet und ohne weiße Außendame verwendet. Beide möglichen Königszüge müssen gegen alle erfassten Figuren sicher sein. Die Linien nach unten sind blockiert. Ein einzelner äußerer Läufer der betreffenden Farbe kann nicht beide Fluchten sperren. Wegen des Übergangs bei Umwandlung kann keine frühere Umwandlung diese Voraussetzung zerstören.

Zwischenspeicher vergleichen die Stellung und die maßgeblichen Zähler, den Bereich, die Phase und gegebenenfalls die gespeicherten Figuren und Bestände. Ein Hashwert allein genügt nicht. Vorschläge für die Reihenfolge schwarzer Züge ersetzen keinen Legalitäts- oder Sicherheitstest. Eine erfolglose Suche mit eingeschränkten schwarzen Antwortmöglichkeiten belegt keinen weißen Gewinn.

## Fallaufteilung

### Erste Landung im zweiten oder dritten weißen Zug

[checkearly.py](search/checkearly.py) erzeugt die legalen Zugfolgen erneut mit python-chess. Die Vereinigung der positiven Listen erfolgt über die vollständigen UCI-Zugfolgen. Die [kumulierten Zahlen](logs/checkearly.log) enthalten jede Folge höchstens einmal.

| Nach Hinzunahme der Prüfung | Zweiter Zug | Dritter Zug |
| --- | ---: | ---: |
| [Direkte Suche](search/pair.cpp) | 9 | 659 |
| [Gruppen nach Figur und Ziel](logs/groups.log) | 12 | 914 |
| [Sofortige Rückschläge](logs/take.log) | 12 | 925 |
| [h5](logs/fh5.log) | 13 | 1.001 |
| [La6](logs/da6.log) und [Lb5](logs/db5.log) | 17 | 1.001 |
| [Sonderfälle mit Rückschlag](logs/recapture.log) | 17 | 1.006 |
| [Übrige Übergänge](logs/transfer.log) | 24 | 1.006 |

[groups.cpp](search/groups.cpp) verfolgt die Partie ab der Grundstellung. Nach der ersten ruhigen Landung setzt Schwarz den Aufbau nur fort, wenn der konkrete Zug legal ist. Kommt eine zweite Landung, werden Zielfeld, neuer Figurentyp, eventueller Verbleib der ersten Figur und ein eventueller Schlag berücksichtigt. Bleibt die erste Figur bis nach dem fünften weißen Zug allein an ihrem Platz, entspricht die lokale Belegung derjenigen unmittelbar nach einer ersten Landung auf dasselbe Feld im fünften Zug. Für die verwendeten Figuren ist der Eintritt geometrisch möglich. Bei Rückzug im vierten oder fünften Zug ist nach …Sf6 beziehungsweise …Dd7 die obere Hälfte frei von Weiß. Die Fälle ab Zug fünf weiter unten gelten für beliebiges zugelassenes Außenmaterial und sogar noch sechs Landungen. Hier genügen fünf. Bei Rückzug im dritten Zug wird eine zusätzliche konkrete weiße Runde benötigt.

[front.cpp](search/front.cpp) prüft 2.h5 und sämtliche Erstlandungen auf h5 im dritten Zug. [bridge.cpp](search/bridge.cpp) und [transfer.cpp](search/transfer.cpp) nutzen Ergebnisse einer Erstlandung im dritten Zug nur dann erneut, wenn bei der zweiten Landung die lokale schwarze Stellung, die weiße Belegung und die Zähler übereinstimmen. Das erste Ziel war dabei unbesetzt. Die Gruppen für La6, Lb5, Se5, Sg5, e5 und g5 sowie die h5-Prüfung decken die jeweiligen späteren Zustände ab. Bei einem Rückzug schon im dritten Zug wird auch der vierte weiße Zug auf dem vollständigen Brett gespielt.

Die ausgelagerten Fälle haben eigene Prüfungen ab der Grundstellung.

* [c6.cpp](search/c6.cpp) erfasst beide Zugfolgen mit 2.Lb5 d6 3.Lxc6+ bxc6. Bei einer nächsten Landung wird sofort reagiert, bei einem Zwischenzug folgt …Le6.
* [recapture.cpp](search/recapture.cpp) behandelt nach der zweiten Landung Se5–d7, Se5–g6, g5–g6 und beide Dh5xf7. Dazu kommen alle fünf Erstlandungen durch Lxf7+ oder Dxf7+ im dritten Zug. Auf f7 nimmt jeweils der König. Nach konkreten Antworten werden die weißen Materialbestände neu vom vollständigen Brett abgelesen. In der zusätzlichen Vollbrettsuche scheitert der Versuch bei einer unberücksichtigten Umwandlung.
* [centre.cpp](search/centre.cpp) prüft die beiden Zugreihenfolgen mit e5 und Dh5. Nach …Le6 werden sämtliche legalen weißen Züge verlangt. Die [290 Aufrufe](logs/centre.log) zählen nur die dortigen Aufrufe der Antwortsuche, nicht die tieferen lokalen Teilbäume.

### Erste Landung im vierten oder fünften weißen Zug

[middle.cpp](search/middle.cpp) erfasst direkt 20.945 von 32.221 Zugfolgen im vierten Zug. Die acht ausgenommenen Ziele ergeben zusammen die übrigen 11.276.

| Erstes Ziel | Zugfolgen | Nachweis |
| --- | ---: | --- |
| a6, c5, e5 | 2.429 + 1.456 + 2.775 | […Sf6 mit der ersten Figur auf ihrem Feld](search/develop.cpp) |
| b6, g6 | 278 + 461 | […axb6 oder …hxg6](search/quiet.cpp) |
| e6 | 471 | […fxe6](search/extra.cpp) |
| f7 | 121 + 2 | [Dxf7 Lxf7](search/extra.cpp) und [Txf7 Lxf7](search/rook.cpp) |
| h5 | 3.283 | […Sf6 und genaue Prüfung des fünften Zugs](search/h5.cpp) |

Nach einem sofortigen Rückschlag ist die weiße Figur aus dem Vorrat entfernt. Bei einem Zwischenzug kann …Sf6 folgen, nach Txf7 bei einem weiteren Zwischenzug auch …Le6. Frühere zweite Landungen werden konkret geprüft. Bei der ersten Landung im fünften Zug genügen die 84 geometrischen Paare. Nach einem Schlag auf e6 wird …fxe6 mit dem dann verbleibenden Material geprüft. [count.py](search/count.py) überprüft die Fallzahlen und gesonderte Fortsetzungen mit python-chess.

### Erste Landung im sechsten Zug oder später

[late.cpp](search/late.cpp) prüft das Turmpendel und alle 84 möglichen Paare je Stellung. Bei Ta8 besteht die Prüfung direkt für alle 20 Ziele. Bei Tc8 gelingt sie für 16 Ziele direkt. Auf h5, g5, e5 und h6 wird …Ta8 gespielt und **die eingetretene Figur bleibt in der Prüfung erhalten**. [geometry.py](search/geometry.py) erzeugt die Obermenge möglicher Eintritte unabhängig und kontrolliert die 20 Paare dieser vier Ziele sowie die Übergänge mit stehen gebliebener Figur im fünften Zug.

### Dritter Schlag bei bestimmten ersten Landungen

[three.cpp](search/three.cpp) prüft den Aufbau bis zur jeweiligen Phase und startet für jedes [aufgelistete Ziel](logs/three.log) mit sechs verbleibenden Landungen und drei zugelassenen Schlägen. Das Ziel muss schwarz besetzt sein. Der erste Schlag lässt somit fünf Landungen und zwei Schläge übrig. Nach vier schwarzen Zügen gilt das für a7, h7 und d6. Nach fünf schwarzen Zügen sowie in der zweiten Turmstellung kommen c6 und g7 hinzu. Jede dieser Teilstrategien genügt auch für die schwächere Bedingung mit insgesamt zwei Schlägen. Ihre Auswahl hängt nur von der ersten Landung und der schon erreichten Stellung ab. Andere Ziele sind durch diese Zusatzprüfung nicht entschieden.

### Getrennte Prüfung der Punktkosten

[opening.cpp](search/opening.cpp) verwendet für frühe Erstlandungen die vollständige Stellung bis zu einer erfolgreichen Übergabe an [weight.hpp](search/weight.hpp). [after.cpp](search/after.cpp) prüft alle späteren Phasen. Der Preis ist allein vom Zielfeld des Schlags abhängig. Die Zählung gilt einschließlich der letzten Landung. Eine Auslassung im unbekannten Gebiet kann keinen Schlag auf eine schwarze Figur verdecken. Diese Prüfung ist für den Nachweis mit zwei beliebigen Schlaglandungen entbehrlich.

## Was offen bleibt

Die [Lean-Reduktion](lean/TwoStrikes.lean) verlangt für die uneingeschränkte sechste Landung die Fortsetzung bei **jedem** dritten Schlag aus derselben Tabelle. Dieser Schlag kann schon selbst Matt sein. Andernfalls bleiben höchstens drei Landungen. Die Prüfung mit zwei Schlägen darf genau vor diesem Ereignis abbrechen. Die zusätzlichen Untersuchungen mit Punktkosten erlauben manche dritten Schläge, liefern aber keine gemeinsame Fortsetzung für alle solchen Fälle.
