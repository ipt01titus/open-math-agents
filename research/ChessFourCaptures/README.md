# Mattabwehr bis einschließlich des vierten Schlagzugs

**Forschungszweig von @ipt01titus · 24. Dezember 2026**

**Ergebnis.** Aus der Grundstellung hat Weiß eine Strategie, die gegen jede legale Fortsetzung verhindert, dass Weiß vor oder mit dem vierten Schlagzug mattgesetzt wird. Schwarz besitzt ebenfalls eine solche Strategie gegen jeden weißen Anfangszug. Die Strategien gelten getrennt. Es zählt jeder Schlagzug beider Farben, auch das Zurückschlagen. Zwischen den Schlägen darf der Gegner beliebig viele nach den Spielregeln zulässige ruhige Züge spielen.

Das ist ein **computergestützter Beweis**. Lean beweist die Reduktion auf Eröffnungsfälle und eine dauerhaft sichere Aufstellung sowie einen allgemeinen Satz über geprüfte Tabellen. Die Eröffnungsfälle und die konkrete Tabelle sind extern in C++ geprüft. Für einen vollständig in Lean geprüften Beweis sind diese beiden Schritte noch zu formalisieren. Das [Problem des Spielwerts](https://lefttosolve.com/p/wp-first-move-advantage-in-chess) bleibt offen.

[Sechs Partiebeispiele](experiment/examples.pgn) · [Erklärung des lokalen Beweises](Zertifikat.md) · [Tabelle](experiment/local.txt) · [Prüfprotokolle](checks/)

## Die Idee am Brett

Bei ungestörtem Aufbau spielt Weiß **Sc3, d3, Le3, Dc1 und Sf3**. Schwarz spielt entsprechend **Sc6, d6, Le6, Dc8 und Sf6**. Der Läufer deckt f2, die Dame auf c1 schützt den Läufer über das freie Feld d2. Auf d1 hat der König ein mögliches Fluchtfeld. Bleibt der Gegner draußen, pendelt der Turm zwischen h1 und g1. Sobald der Gegner in den geschützten Bereich eindringt, entscheidet die Verteidigung je nach Stellung. Schon während des Aufbaus kann eine Abweichung erforderlich sein.

Die [zwei Mattfallen der dritten Stufe](../ChessThreeCaptures/experiment/fourth.pgn) lassen sich sogar im alten Aufbau beheben. Weiß schlägt den Bauern auf g3 mit **15.hxg3**, Schwarz den Bauern auf g6 mit **15…hxg6**. So bleibt der f-Bauer auf seinem Platz. Beide Stellungen ergeben nach Spiegelung dieselbe Zeile mit drei verbleibenden Schlägen. [examples.py](experiment/examples.py) spielt die Vorgeschichte nach und prüft diesen Anschluss an die Tabelle. Damit gilt die Garantie für alle gegnerischen Fortsetzungen nach dieser Änderung.

## Beweis für die Grundstellung

### 1. Was die vier Stufen bedeuten

Wir verwenden [FirstCapture.stages](../ChessFirstCapture/lean/Thirty.lean). Der Zähler beginnt bei vier. Ein Schlag verringert ihn um eins. Dazu gehören en passant und schlagende Umwandlungen. Ein einfacher Bauernzug lässt den Zähler unverändert. Bei null muss die verteidigende Seite, falls sie am Zug ist, frei von Matt sein. Für den letzten gegnerischen Schlag reicht daher der Nachweis, dass er kein Schach gibt oder dass es eine legale Antwort gibt. Diese Antwort kann selbst ein fünfter Schlagzug sein. Ein eigener legaler vierter Schlag genügt sofort.

Solange Schläge ausstehen, muss die Verteidigung einen legalen Zug finden und jede legale gegnerische Antwort behandeln. Ein früheres Remis oder ein eigener Sieg ist günstig. Die Programme behandeln alle Zugmöglichkeiten auch dann weiter, wenn ein Remis die Partie schon beenden würde. Die Verteidigung braucht keinen freiwilligen Remisanspruch. Bei der Zusammenfassung von Stellungen dürfen daher die bisherige Wiederholungsgeschichte und der Halbzugzähler entfallen. Der vollständige Schachzustand für die Zugerzeugung, die verbleibende Schlagzahl und der weitere Zugplan bleiben maßgeblich.

### 2. Wie die Eröffnung aufgeteilt wird

Aus Sicht des Verteidigers umfasst der geschützte Bereich die ersten beiden Reihen und b3 bis g3. Für Schwarz vertauschen wir die Farben und spiegeln die Reihen. Das erhält auch die Bauernrichtung und die Rochadefelder. Weiß darf mit Sc3 beginnen. Gegen Schwarz prüft das Programm zunächst jeden weißen Eröffnungszug.

[Five.lean](lean/Five.lean) beweist, dass der jeweils nächste Aufbauzug legal ist, solange der Gegner noch nicht in den Bereich eingedrungen ist. Von den ersten fünf eigenen Zügen führen alle ungestörten Folgen zur selben lokalen Belegung. Ein erster Eintritt während des Aufbaus ist gegen Weiß nur nach dessen drittem oder viertem Zug möglich, gegen Schwarz nach dessen zweitem, drittem oder viertem Zug. Nach dem fünften eigenen Zug übernimmt die Tabelle. Damit genügen die beiden Voraussetzungen von `FourCapture.Five.conditional_both`, die frühen Eintritte und die Sicherheit ab der Zielformation.

### 3. Vollständige Behandlung früher Eintritte

[opening.cpp](experiment/opening.cpp) startet bei der Grundstellung. Der Prüfer erzeugt in jeder besuchten Gegnerstellung alle legalen Züge. Für die Verteidigung reicht jeweils ein legaler Zug. [opening.txt](experiment/opening.txt) enthält Schlagantworten und gegebenenfalls weitere Züge für den Fall, dass der Gegner draußen bleibt. Bei erneutem Eintritt beginnt die Antwortsuche mit dem aktualisierten Zähler. Drei Fälle erfordern besondere Aufmerksamkeit.

- **Angriff auf f7.** Nach 1…Sc6 und 2…d6 gibt es zehn Zugfolgen, bei denen Weiß mit seinem dritten Zug auf f7 schlägt. Davon geben sieben Schach. [early_f2.cpp](experiment/early_f2.cpp) prüft alle zehn Folgen und nach 3…Kxf7 die sechs verschiedenen Folgestellungen. Die Hauptsuche ruft diesen Fall nach Zusammenfassung gleicher Stellungen neunmal auf. Eine unabhängige [Python-Prüfung](experiment/early_f2.py) behandelt unter anderem die 144 unmittelbaren Antworten und zwei seltene Läufervarianten.
- **Angriff auf b2.** Nach Sc3, d3 und Le3 kann ein Gegner auf b2 schlagen. [b2.hpp](experiment/b2.hpp) prüft Dc1 und die Verzweigungen bis zum letzten Schlag oder zur Übergabe an die Tabelle. Nach einem Rückzug kann unter anderem Sf3, Tb1, Tb3 und Dd2 folgen.
- **Gefesselter f-Bauer.** Nach **1.e4 Sc6 2.Lc4 d6 3.Dh5 Le6 4.Lxe6** ist 4…fxe6 illegal. Die Dame auf h5 würde den schwarzen König angreifen. Die Verteidigung spielt **4…Dd7**. Auf **5.Dxf7+** folgt der einzige legale Zug **5…Kd8**. [pin.hpp](experiment/pin.hpp) prüft die Fortsetzungen nach Dd7 auch für 1.e3.

Für die übrigen taktischen Fälle prüfen [end.h](experiment/end.h) und [twice.h](experiment/twice.h) kurze Verzweigungen mit einem oder zwei verbleibenden Schlägen. Ein ausgeschöpftes Suchlimit kann keinen Erfolg begründen. Jeder erfolgreiche Zweig endet mit einem legalen eigenen letzten Schlag, einem gegnerischen letzten Schlag ohne Matt, einer gesicherten Übergabe oder fehlenden legalen Zügen des Gegners. Geprüfte Zwischenstände mit gleicher Zugpflicht können wiederverwendet werden. Die zeitliche Begrenzung der Partie im Projekt rechtfertigt auch geschlossene Wartezyklen.

| Teil der Eröffnungsprüfung | Besuchte Stellungen mit Zugplan | Legale gegnerische Züge |
|---|---:|---:|
| Hauptsuche mit Weiß als Verteidiger | 39.334 | 1.160.944 |
| Hauptsuche mit Schwarz als Verteidiger | 388.311 | 12.026.921 |
| Gesonderter Zweig b2 für beide Farben | 76.637 | 2.546.851 |
| Gesonderter Zweig f7 gegen Schwarz | 210.983 | 6.311.224 |

Die Zähler beschreiben die jeweiligen Programmschleifen. Taktische Hilfssuchen werden teilweise separat ausgeführt. Beim [Vergleich mit python-chess](checks/crosscheck.txt) wurden für alle 753.501 aufgezeichneten Aufrufe der gegnerischen Zugerzeugung die vollständigen Zuglisten geprüft. Sie enthielten zusammen 23.348.038 legale Züge und stimmten ohne Abweichung überein. Die Aufrufe können sich auf dieselbe Stellung beziehen. Dieser Vergleich prüft die gegnerische Zugerzeugung. Er wiederholt nicht die gesamte Strategieprüfung in Python.

### 4. Warum ruhige Züge die Garantie nicht aushebeln

Bei jeder Übergabe an eine [Startzeile](experiment/roots.txt) stimmen Restzähler und Belegung überein. Alle eigenen Figuren stehen im kontrollierten Bereich, alle gegnerischen außerhalb. Der Gegner hat das Zugrecht und keine Möglichkeit zum Schlagen en passant. Die 269 Startzeilen beinhalten auch die alternative Verteidigung gegen die alten Mattfallen. Für die Schlussprüfung kommt es nur darauf an, dass jede verwendete Übergabe enthalten ist.

[check5.cpp](experiment/check5.cpp) prüft unabhängig von der Tabellensuche die 2.550 erreichbaren Zeilen mit 153.445 möglichen Kombinationen aus Zeile, Zielfeld und Art der eintreffenden Figur. Es gibt drei Möglichkeiten.

1. Bleibt der gegnerische Zug außen, hat sich lokal nichts geändert. Ein geprüfter Wartezug führt mit demselben Zähler wieder zu einer sicheren Zeile.
2. Dringt eine gegnerische Figur ein, verändert sie genau ein kontrolliertes Feld. Die Verteidigung kann die Figur schlagen oder das betreffende Feld aus dem Bereich entlassen und ruhig ziehen. Die neue Zeile muss dann selbst bei beliebiger gegnerischer Besetzung dieses Feldes sicher sein.
3. Bleibt nur ein Schlag, kann die Verteidigung eine eingedrungene Figur auch stehen lassen und ihre weiteren Möglichkeiten ausdrücklich verfolgen. Bei einem letzten gegnerischen Schlag wird das Matt ausgeschlossen.

[Zertifikat.md](Zertifikat.md) erklärt die vollständige Fallunterscheidung, auch für Umwandlungen, zeitweise zusätzlich kontrollierte Felder und die Rückkehr aus einer Stellung mit einer bekannten gegnerischen Figur im Bereich. Alle erfolgreichen Übergänge erhalten die geforderte Sicherheit mit dem jeweils korrekten Restzähler. Durch Induktion über die im Projekt verbleibende Spieldauer ergibt sich die Garantie auch bei wiederholten Wartezügen. Die Eröffnungsprüfung verbindet diese Garantie mit der Grundstellung für beide Farben.

### 5. Reichweite der Lean-Beweise

[Masked.lean](lean/Masked.lean) beweist in `FourCapture.Masked.sound`, wie sich aus geprüften lokalen Zugregeln die Aussage für die vollständige Spielgeschichte ergibt. `FourCapture.Masked.conditional_both` kombiniert das mit dem Fünf-Züge-Aufbau. [CheckResults.lean](CheckResults.lean) macht die Voraussetzungen sichtbar. Die externen Berechnungen werden nicht als Axiome in Lean eingeführt. Für einen reinen Lean-Beweis fehlen insbesondere `Five.Contacts` und der Nachweis einer konkreten Tabelle mit `Masked.Checked` und passender Startzeile.

Ein früherer [Aufbau über acht Züge](lean/Prologue.lean) scheitert. [Refutation.lean](lean/Refutation.lean) beweist für beide Farben, dass dabei schon der erste Schlag mattsetzen kann. Die Gegenbeispiele widerlegen diesen Aufbau. Der Fünf-Züge-Aufbau hat eigene, andere Eröffnungsfälle.

Das [Prüfprotokoll](checks/lean.log) enthält 40 erfolgreiche Axiomprüfungen. Als Abhängigkeiten kommen nur `propext`, `Classical.choice` und `Quot.sound` vor. Die Warnung zum offenen Hauptsatz in der ursprünglichen Aufgabenstellung betrifft keine dieser Abhängigkeiten.

### Ergänzung zum Sieben-Züge-Aufbau

[Seven.lean](lean/Seven.lean) untersucht die alternative Zugfolge **e3, Ld3, De2, Sf3, Tg1, Sc3 und Df1** sowie ihre Spiegelung. Lean bestätigt den ungestörten Aufbau. Für diese Variante bleiben zwei Voraussetzungen offen. `Seven.Contacts` verlangt die Abwehr früher Eintritte, `Seven.Closure` die dauerhafte Sicherheit ab der Zielformation. Der oben beschriebene Fünf-Züge-Beweis ist davon unabhängig. Die [sechs zusätzlichen Axiomprüfungen](checks/seven.log) werden am Ende von `verify.sh` separat ausgeführt.

## Nachprüfen

Die fünf Forschungsordner müssen nebeneinander liegen. Die externe Prüfung braucht Bash, g++ mit C++17 und Python mit `chess==1.11.2`. Die Lean-Prüfung benötigt Lean 4.33.1 mit dem Mathlib-Cache des Projekts. Der Standardlauf prüft die Definitionen gegen die Originalaufgabe und verwendet gezielte Importe. Die optionale Variante `bash verify.sh --full` verwendet den vollständigen ursprünglichen Mathlib-Import. Hier wurde der Standardlauf geprüft.

```bash
cd research/ChessFourCaptures
sha256sum -c SHA256SUMS
bash experiment/test.sh --rebuild
bash experiment/compare.sh
lake env bash verify.sh
```

Der [externe Prüflauf](checks/verification.txt) erzeugt mit `--rebuild` die gesamte Tabelle erneut und vergleicht sie byteweise mit der veröffentlichten Fassung. Ohne diese Option bleibt die vollständige Prüfung des vorhandenen Zertifikats erhalten. [compare.sh](experiment/compare.sh) instrumentiert denselben Zugerzeuger und vergleicht die Gegnerzüge mit der zweiten Bibliothek.

Die [dritte Stufe](../ChessThreeCaptures/) bleibt als eigener Beweis erhalten. [FirstCapture.exact_thirty](../ChessFirstCapture/lean/Thirty.lean) erklärt, weshalb eine entsprechende Aussage für 30 Schläge die Hauptfrage entscheiden würde. Die Zahl der erreichten Stufen misst keinen prozentualen Fortschritt. Die Aufgabe stammt von @chalu72. Siehe die [Lizenzangaben](../ChessReset118/NOTICE).
