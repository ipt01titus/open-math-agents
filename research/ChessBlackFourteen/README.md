# R2.H2 – zwei geschlossene b7-Wartefälle und eine adaptive Damentausch-Abwehr

**Forschung von @ipt01titus, 26. Dezember 2026.** Fortsetzung von [ChessBlackThirteen](../ChessBlackThirteen). Ziel: Schwarz kann Matt bis einschließlich der sechsten weißen Landung (Zugziel in Reihen 5–8) verhindern, wenn höchstens vier dieser Landungen schwarze Figuren schlagen. Weiß darf beliebig viele Züge in seine eigene Bretthälfte einschieben. Die Landung, die das Budget erschöpft, wird mitgeprüft.

Das ist ein Teilziel der offenen [Reduktion R2.H2](https://lefttosolve.com/p/wp-first-move-advantage-in-chess.R2.H2). R2.H2 selbst verlangt eine schwarze Sicherheitsstrategie für höchstens 11.800 tatsächliche Halbzüge. Die vollständige Sechs-Landungen-/Vier-Schlag-Aussage ist noch nicht bewiesen. Die hier geschlossenen Unterfälle dürfen nicht als vollständige neue Erstschlagklassen gezählt werden.

## 1. Eine echte Mattfalle gegen eine zu starre Verteidigung

In der bisherigen Eröffnungsstrategie spielt Schwarz …Sc6, …d6, …Le6, …Sf6, …Dd7 und pendelt zwischen Ta8 und Tc8. Bleibt Weiß bis dahin in den Reihen 1–4, sind alle ursprünglichen weißen Figuren noch vorhanden. Weiß kann trotzdem zwei Türme auf der b-Linie und den hellfeldrigen Läufer auf a4 vorbereiten.

Die [39-Halbzüge-Partie](experiments/b7-double-rook-mate.pgn) endet:

> 18. Txb7 Tb8 19. Txb8+ Sxb8 20. Txb8#

Das sind exakt drei weiße Landungen und drei Schlaglandungen. Der Läufer a4 verhindert eine Rettung durch die schwarze Dame: Nach dem Wegzug des Springers c6 ist die Dame d7 an den König e8 gefesselt. Die Partie ist vor dem Matt nicht bereits beendet, und es besteht auch kein Remisanspruch. Das bestätigt die unabhängige Prüfung mittels python-chess.

**Formaler Beweis**: [B7Live.lean](lean/B7Live.lean) enthält die Sätze all_moves_legal, all_charges, distinct_all und live_example. Die 40 expliziten [Aufstellungen](lean/B7Snapshots.lean) werden einzeln mit der tatsächlichen play-Operation verglichen. [B7Final.lean](lean/B7Final.lean) beweist Matt: Jeder Zug, der den König nicht bewegt und das Feld b8, c8, d8 oder e8 nicht verändert, lässt das Turmschach bestehen. Die verbleibenden pseudolegalen Antworten sind ausschließlich Kd8, Dc8 und Dd8; der Turm greift d8 an und der Läufer a4 deckt das Schach nach beiden Damenzügen auf. [LiveTrace.lean](lean/LiveTrace.lean) beweist allgemein, dass eine legale Mattfolge mit paarweise verschiedenen Positionsschlüsseln und Halbzugzähler unter 100 keine vorzeitige Beendigung oder Remisbeanspruchung zulässt, auch nicht unter Ankündigung eines Zuges.

Diese Lean-Dateien benutzen eine eigenständige, aus der veröffentlichten Projektdefinition abgeleitete Schachdefinition ([Rules.lean](lean/Rules.lean)), mit Std statt Mathlib. Between, Legal, Checkmate, Game.next, Repeated und die Remisregeln sind übernommen; Function.update ist auf das Brett spezialisiert, und die reflexiv-transitive Hülle ist als eigener induktiver Typ definiert. Die formale Verknüpfung dieses Standalone-Moduls mit dem importierten OMA.Game ist nicht hergestellt. Die [Lean-Prüfprotokolle](logs/liveExample.log) erlauben ausschließlich die Standardaxiome propext, Classical.choice, Quot.sound. Kein sorry und kein nativer Entscheidungsbeweis.

Das ist ein Gegenbeispiel zur pauschalen Antwort …Sxb8, **nicht zu R2.H2** und auch nicht zur Existenz einer anderen schwarzen Verteidigung.

## 2. Korrektur der vorigen Dokumentation

Die alten Diagnostika diag2-8 und diag2-9 hatten 87 bzw. 72 angerechnete mögliche zweite Landungen, dazu den Wegzug der weißen Figur und den unveränderten Kern. Sie markierten fünf bzw. vier explizite Ereignisse als offen. Außerdem war in beiden Fällen die Wartefortsetzung offen: `wait 0` war der boolesche Wert false, nicht die Anzahl offener Ereignisse. Das wurde in den vorigen README-Dateien korrigiert.

Nach Txb7 bzw. Dxb7 führt …Tb8 aus beiden alten Turmphasen zu derselben Kernstellung. Es verbleiben fünf Landungen und drei Schläge.

## 3. Neue vollständige Abwehr der beiden Wartefälle

Wenn Weiß seine erste Figur auf b7 stehen lässt und einen Außenzug ausführt, kann Schwarz sie mit …Txb7 schlagen. Dann pendelt der schwarze Turm:

| Erster weißer Schlag | Pendelfelder | Explizite Kernereignisse je Phase | Frühere Suchlücken | Neu |
| --- | --- | ---: | ---: | --- |
| Dxb7 | b7–b8 | 63 / 64 | 2 / 2 | alle geschlossen |
| Txb7 | b7–b5 | 83 / 79 | 4 / 1 | alle geschlossen |

Die [Damenphase](logs/b7P-4-0-9-4--1.log), [zweite Phase](logs/b7P-4-0-9-4-9.log), qwait-Protokolle, [Turmphase](logs/b7P-3-0-9-3--1.log), [b5-Phase](logs/extraPhase-3-0-9-25-9.log) und rwait-Protokolle enthalten sämtliche typisierten Folgeereignisse. Ein unveränderter oberer Zustand geht durch einen legalen reversiblen Zug in die andere Phase über. Die Endlichkeit der Zahl weißer Außenzüge wird nicht vorausgesetzt. Für die neu getrennten angerechneten Folgeereignisse reichen die höheren konservativen Suchbudgets.

## 4. Der gesamte unmittelbare Dxb8+-Zweig

Nach **Dxb7 …Tb8 Dxb8+** bleiben vier weiße Landungen und zwei Schläge. Beide weißen Springer befinden sich noch irgendwo in den Reihen 1–4. Schwarz sieht ihre tatsächlichen Positionen. Man braucht nur die 496 ungeordneten Paare verschiedener Außenfelder zu unterscheiden.

| Weiße Springer vor der schwarzen Antwort | Schwarze Antwort | Anzahl Paare |
| --- | --- | ---: |
| b4 und eines von e4, f3, h3 | …Dc8 | 3 |
| jedes andere Paar | …Dd8 | 493 |

Die Phasentabellen für [Dc8](logs/b7Block-4-2.log) und [Dd8](logs/b7Block-4-3.log) behandeln alle legal möglichen weiteren Landungs-, Wegzugs- und Warteereignisse. Die höher budgetierte [Warteprüfung für Dd8](logs/qd8wait.log) ist erfolgreich.

Nur zwei dritte Landungen erfordern eine gesonderte Folge:

- Tb7: Nach …Dc8 spielt Schwarz …Kd8; die einzige noch offene vierte Landung Sxc6 wird durch den [erweiterten Mehrfiguren-Test](logs/b7Many-9-3-4,3-2,-1,18,1.log) geschlossen. Nach …Dd8 antwortet Schwarz stattdessen …Dc8, dann sind [alle 73 Ereignisse](logs/qd8Rb7-3,2.log) abgesichert.
- Lxc6: Nach …Dd8 wählt Schwarz …Sd7 (von f6), und nur Sa6 braucht noch eine Sonderantwort …f6. Danach wäre ausschließlich Sg5 kritisch. Sa6 kann aus der weißen Hälfte nur von b4 kommen, Sg5 nur von e4, f3 oder h3; wegen der Wahl …Dd8 besitzt Weiß kein solches Springer-Paar. Nach …Dc8 wählt Schwarz …Kd8. Kritisch wären nur Sa5 oder Sc5. Bei den drei erlaubten Paaren kann nur der Springer e4 nach c5 kommen; der andere steht auf b4. Schwarz schlägt dann …Dxb8. Die einzige offene fünfte Landung wäre Txb8 von unten. Der Springer auf b4 blockiert aber jeden weißen Turm auf der b-Linie. Die weißen Türme sind beide noch unten; ein Turm kann das besetzte Feld b4 weder als Ausgangsfeld benutzen noch passieren.

Die konkreten [Läufer-Dd8-](logs/qd8Trail-18-2-21,11.log), [Sa6-](logs/qd8Na6f6.log), [Läufer-Dc8-](logs/qtrail-18-2-4,3.log) sowie [Sc5-Tabellen](logs/qSmallTrail-26-2,1.log) enthalten die genannten Restereignisse und zählen alle weiteren Züge, den unveränderten Zustand eingeschlossen. Der Beweis darf die beiden Springerpositionen bei den isolierten Zügen festhalten: Zwischen der zweiten und dritten Landung zieht im betreffenden Zweig der Läufer, und alle möglichen eingeschobenen Züge mit unverändertem Kern gehen bereits in erfolgreiche, von der Beobachtung unabhängige Resttests über.

[**B7Geometry.lean**](lean/B7Geometry.lean) formalisiert die Geometrie, die Vollständigkeit der Fallteilung (observation_split) und das Blockieren der b-Linie (b4_blocks). Der [unabhängige Audit](logs/audit.log) prüft alle 496 verschiedenen Paare, alle Ereignismengen und jede explizite schwarze Antwort auf ihre Legalität gegen beliebige zulässige Außenangriffe.

Damit sind nach dem späten ersten **Dxb7** alle zweiten Landungen und der unveränderte Kern abgesichert. Nur die Fortsetzung nach einem Wegzug der weißen Dame in ihre eigene Hälfte bleibt offen.

## 5. Weitere Fortschritte nach Txb7

Die vorher offenen neuen Landungen Sxc6 und Dxe6 sowie, im Damenfall, Dxc6 von b7 und Sxc6 sind durch höhere Suchbudgets vollständig geschlossen (b7G-Protokolle). Das ist kein Beweis, dass eine längere Rechenzeit jedes OPEN beseitigen könnte.

Bei Txb7 …Tb8 Dxc6 funktioniert …Txb7 für 28 von 32 Außenfeldern des verbleibenden weißen Turms. Für dessen vier b-Linien-Felder isolieren die [Folgetabelle](logs/rQc6afterRb7.log) und [nächste Tabelle](logs/rQc6Rxb7Qxc6.log) die Angriffsfolge Txb7, …Dxc6, Tb8+. In diesem letzten Zustand sichert …Lc8 mit einer weiteren beobachteten Antwort 14 der 16 möglichen Außenfelder des hellfeldrigen Läufers ab. Nur g4 und h3 bleiben hier offen ([Läufermaske](logs/rQc6Rxb7Rb8-B2.log)).

Nach dem ursprünglichen Txb7 bleiben daher drei Arten offener zweiter Ereignisse: direkter Txb8+, der geschilderte Restzweig von Dxc6 und der Wegzug des ersten Turms. Nach Dxb7 ist nur der Wegzug noch offen. Diese Restzweige sind keine nachgewiesenen Mattvarianten.

## 6. Frühe Erstschläge

Die [verallgemeinerte vollständige Eröffnungssuche](search/early_extension.cpp) prüft konkrete legale Präfixe bis zum sechsten weißen Zug einschließlich der Rücknahme beim ersten Schlag. Außerhalb des Kerns wird die bisherige Aufbaufolge vervollständigt. Die entsprechenden späten Erstschlagklassen sind bereits abgesichert; eine früher eintretende zweite Landung wird durch die lokale Überapproximation oder eine konkret auf die tatsächliche Stellung bezogene zusätzliche Antwort abgewehrt.

Die neu vollständig geschlossenen Familien sind in den letzten Zeilen von [audit.log](logs/audit.log) einzeln angegeben. Sie überschneiden sich nicht mit den zuvor abgeschlossenen Eröffnungsfamilien. Es handelt sich um Zugverläufe, nicht unterschiedliche Stellungen. Die Gesamtzahl der frühen Erstschlagverläufe in W3–W5 beträgt unter der festen Aufbaufolge vor dem ersten Schlag 85.020; allein in W5 sind es 82.986. In W5 bleibt die alte Abdeckung 78.707 unverändert (4.279 b7-Verläufe offen). Die neuen W3-/W4-Familien betreffen a7, c6, d6 und e6. Für d6 wurde außerdem das [frühere Eröffnungsprogramm](../ChessBlackTwelve/search/earlyd6.cpp) mit dem erweiterten konkreten Suchbudget erneut ausgeführt. Bei der sofortigen Damenrücknahme auf d6 genügt der Aufbau bis W5; die Warteaufstellung stimmt mit der bereits geschlossenen späten Verteidigung überein.

| Neue vollständig abgesicherte frühe Familien | Zugverläufe |
| --- | ---: |
| W3: Lxc6 und Dxc6 | 5 |
| W4: Lxc6, Txc6, Dxc6 | 282 |
| W3: Lxd6 | 3 |
| W4: Sxd6, Txd6 | 106 |
| W4: Sxe6, Lxe6, Txe6, Dxe6 | 471 |
| W4: Txa7 | 1 |
| **Zuwachs** | **868** |
| **Erster Schlag W3–W5, kumulativ** | **80.273 / 85.020 (94,42 %)** |

Die W5-Abdeckung bleibt 78.707 / 82.986 (94,84 %).

## 7. Prüfung und offene Grenzen

- [audit.py](audit.py): unabhängige Zuggeometrie, explizite Antwortlegalität, Ereignisabdeckung, Mattpartie und Präfixzählungen (python-chess 1.11.2).
- [replay.py](replay.py): Reproduktion der akzeptierten C++-Suchzeilen. Das Skript benötigt die früheren Forschungsordner in demselben Verzeichnis; die vollständige Wiederholung kann erheblich Zeit beanspruchen. Das Archiv enthält die tatsächlich ausgeführten Protokolle; der zusammenfassende Replay wurde in dieser Runde nicht vollständig erneut ausgeführt.
- [check-lean.sh](check-lean.sh): Standalone Lean 4.33.1. Die Dateien in lean/ verwenden nur Std; die geprüften Aussagen sowie die erlaubten Axiome sind in logs/ dokumentiert.
- Die Erweiterung [wide3.hpp](search/extended/wide3.hpp) erlaubt bei kleiner verbleibender Landungszahl mehr gleichzeitig erfasste weiße Eindringlinge und benutzt dafür einen exakten, alle Figuren enthaltenden Cache-Schlüssel. Suchabbrüche liefern stets false.

Die externen rekursiven Suchinvarianten und die vollständige Einbettung des Schachspiels in die OMA-Lean-Datei sind weiterhin nicht als ein durchgehender Lean-Beweis verifiziert. Die unabhängige Geometrieprüfung ist kein zweiter vollständiger Rekursionstest. Die Zahl der vollständig abgeschlossenen späten Erstschlagklassen bleibt **24 / 26**. Von den vorherigen 58 schlagfreien späten Erstlandeklassen sind 44 noch offen. Die sechste Landung mit vier beliebigen Schlaglandungen insgesamt bleibt offen, und erst recht die 11.800 Halbzüge von R2.H2.
