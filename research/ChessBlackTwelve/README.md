# R2.H2 · Vier beliebige Schläge unter sechs Landungen

**Stand 26. Dezember 2026. Teilergebnis, nicht die Lösung von R2.H2.**

Die Zielaussage lautet: Schwarz kann aus der Schachgrundstellung jedes Matt bis einschließlich der sechsten weißen Bewegung mit Ziel auf den Reihen 5–8 verhindern, vorausgesetzt bis dahin schlagen höchstens vier solcher Bewegungen. Auch eine Versetzung innerhalb dieser Reihen zählt als Landung. Der vierte Schlag darf die sechste Landung sein. Tritt vorher eine fünfte Schlaglandung ein, reicht die Aussage nur bis unmittelbar vor ihr. Falls beides ausbleibt, soll die Verteidigung bis zum legalen Partieende halten.

[ChessBlackEleven](../ChessBlackEleven) beweist rechnerisch bereits den Satz mit **drei** beliebigen Schlägen. Die in dieser Untersuchung abgesicherten Fälle erlauben **vier**. Die Zahl der weißen Zwischenzüge ist dabei nicht begrenzt. Es geht nicht um Matt in sechs Zügen und nicht bloß um das Überleben von sechs Schlägen unmittelbar hintereinander.

Für die vollständige Reduktion [R2.H2](https://lefttosolve.com/p/wp-first-move-advantage-in-chess.R2.H2) wäre gemäß [Landings.lean](../ChessBlackFour/lean/Landings.lean) eine wesentlich stärkere Garantie durch 5.899 Landungen **ohne** Schlagbeschränkung nötig.

## 1. Eröffnung und fester Warteplan

Solange noch keine erste Landung erfolgt, zieht Schwarz in dieser Reihenfolge

1. …Sc6
2. …d6
3. …Le6
4. …Sf6
5. …Dd7

Danach werden zwei Varianten separat betrachtet:

- A: …Ta8–c8–a8 im Wechsel, wie in den vorausgegangenen Untersuchungen.
- B: …Ta8–b8–a8 im Wechsel.

Beide Wartepläne bleiben sicher, solange alle weißen Figuren auf den Reihen 1 bis 4 stehen. Eine erste Landung darf beliebig spät erfolgen. In Variante A enthält jede der zwei Turmstellungen genau 84 geometrische Erstlandungspaare (Zielfeld, Figurentyp), davon 26 mit Schlag und 58 ohne Schlag. Das sind Obermengen der tatsächlich erreichbaren Paare, keine Häufigkeiten von Partien.

Für eine erste Schlaglandung bleiben noch fünf Landungen und drei Schläge; für eine erste schlagfreie Landung fünf Landungen und vier Schläge. Beide Budgets werden bei jeder späteren Landung aktualisiert, einschließlich des letzten Schlags.

## 2. Abgedeckte Fälle nach abgeschlossenem Aufbau

**Variante A: 20 von 26 Erstschlagklassen und 14 von 58 schlagfreien Erstlandeklassen gelten in beiden Turmstellungen.** Die genau abgedeckten Erstschlagtypen sind:

| Erstschlag | Erfasste weiße Figurentypen |
| --- | --- |
| a7 | Dame |
| b7 | noch keiner |
| c6 | Läufer, Turm, Dame |
| d6 | sämtliche vier |
| e6 | Springer, Läufer, Dame |
| f6 | sämtliche vier |
| g7 | sämtliche zwei |
| h7 | sämtliche drei |
| **Summe** | **20/26** |

Schlagfreie erste Landungen der Dame auf a6, b6, g6, h6, a5, c5, d5, e5 und h5 sind erfasst; zusätzlich alle fünf geometrischen Typen auf f5. In der a8-Phase sind noch weitere erste Klassen gesichert.

**Variante B: 9 von 26 Erstschlagklassen und 21 von 58 schlagfreien Erstlandeklassen.** Erfasst sind alle ersten Schläge auf f6, g7 und h7 und sämtliche ersten schlagfreien Landungen auf a5, b5, f5 und h5. Die schlagfreien Klassen erlauben vier anschließende Schlaglandungen ohne Vorgabe ihrer Reihenfolge.

| Warteplan vor der ersten Landung | Erstschlagklassen in beiden Phasen | Schlagfreie Erstlandeklassen in beiden Phasen |
| --- | ---: | ---: |
| A (a8–c8) | 20/26 | 14/58 |
| B (a8–b8) | 9/26 | 21/58 |

Die Zertifikate in [B24.log](logs/B24.log), [B25.log](logs/B25.log), [B29.log](logs/B29.log) und [B31.log](logs/B31.log) verwenden nach der ersten Landung …g6 und den Zyklus a8–b8. Für Variante A, falls die erste schlagfreie Landung auf f5 in der c8-Phase erfolgt, spielt Schwarz zunächst …Tc8–b8. [swap29.log](logs/swap29.log) prüft sämtliche geänderten oberen Aufstellungen vor …g6. Bei einem unveränderten beobachteten Bereich kann Schwarz …g6 spielen und zur bereits geprüften b8-Phase aus B29 übergehen. Somit gilt der gemeinsame Schutz auf f5 auch bei Variante A, obwohl ihr ursprüngliches Pendel anders verläuft.

Die [Fallliste](cases.json) ist die genaue Spezifikation der zertifizierten Klassen. Die beiden Varianten dürfen **nicht** so zusammengezählt werden, als bildeten sie eine gemeinsame Strategie vor der ersten Landung. Nach Beobachtung der ersten Landung darf Schwarz dagegen zu einem anderen geprüften Wartezyklus wechseln. Die Datei enthält auch solche phasenspezifischen Teilfälle.

Bei a7, c6 und d6 unterscheiden die Programme [layer.cpp](search/layer.cpp) und [mat.cpp](search/mat.cpp) den zuerst eingedrungenen weißen Figurentyp. Ist eine Rechnung mit vollem weißen Außenmaterial nicht erfolgreich, wird sie mit dem um die eben zurückgeschlagene Figur reduzierten Außenmaterial wiederholt. Jedes mögliche zweite Zielfeld wird einzeln überprüft. Die Schnittmenge der zulässigen Typen über alle zweiten Zielfelder ist der nachgewiesene Bestand für diese Erstlandung. Die beiden Turmstellungen müssen getrennt geprüft werden.

Bei d6 kann der schwarze Bauer c7 zurückschlagen, wenn zuerst ein weißer Läufer geschlagen hat. Die Dame d7 ist die Rückschlägerin für die übrigen nachgewiesenen Typen. Der alternative Rückschlag vom e7-Bauern funktioniert für den Läufer ebenfalls.

Bei e6 antwortet Schwarz mit …fxe6. Die Tabellen [seg20.log](logs/seg20.log) und [seg20b.log](logs/seg20b.log) decken mit vollem weißen Außenvorrat sämtliche zweiten Ziele außer e6 ab. Die gesonderten Tabellen für den zuerst geschlagenen Springer, Läufer oder die Dame schließen e6 in beiden Phasen. Der zuerst geschlagene Turm bleibt in diesem Rückschlagplan offen. Die Detailtabellen prüfen auch, welche zweiten Figurentypen geometrisch eintreten können.

## 3. Abgedeckte frühere Erstschläge

**Alle ersten Schlaglandungen auf f6, g7 oder h7 sind unabhängig von der Zugnummer abgeschlossen.** Eine erste Schlaglandung auf f6 ist unter dem Aufbau frühestens im fünften Zug möglich, die ersten Schläge auf g7 und h7 im dritten. Die frühen konkreten Rechnungen und die in Abschnitt 2 abgedeckten späten Klassen ergänzen sich daher lückenlos für diese drei Ziele.

| Weißzug der ersten Schlaglandung | Abgedeckte Fälle | Konkrete Eröffnungsverläufe |
| --- | --- | ---: |
| 3 | g7, h7 sowie Sxd6 | 10 von 32 |
| 4 | g7, h7 sowie Dxd6 | 511 von 2.002 |
| 5 | d6, f6, g7, h7 sowie Dxc6 | 46.828 von 82.986 |

Die absoluten Zahlen zählen Zugverläufe, nicht unterschiedliche Endstellungen. Der Zuwachs im fünften Zug setzt sich zusammen aus 13.033 auf d6, 11.350 auf f6, 5.206 auf g7, 9.950 auf h7 und 7.289 Damenlandungen mit Schlag auf c6. Die [Geometrie- und Präfixprüfung](logs/audit.log) kommt auf 47.349 von 85.020 frühen Erstschlagverläufen insgesamt; das ist keine Quote der Lösung von R2.H2. Die schlagfreien frühen Erstlandungen sind hier noch nicht erledigt.

Für Dxc6 im fünften Zug spielt Schwarz …bxc6; [gate5-18.log](logs/gate5-18.log) prüft die geänderten Aufstellungen vor und nach …Dd7. Alle drei geprüften Phasen sind abgeschlossen; die erste Tabellenzeile allein genügt im Verbund mit [mat18.log](logs/mat18.log).

### f6 im fünften weißen Zug

Auf eine erste Schlaglandung auf f6 antwortet Schwarz mit …exf6. Endet der darauf folgende weiße Zug in der weißen Bretthälfte, reicht …Dd7. Die danach erreichte schwarze Aufstellung entspricht genau dem geprüften späten Fall. Für einen unmittelbar folgenden weißen Zug mit Ziel auf den Reihen 5 bis 8 findet die [geometrische Tabelle](logs/G21-0--1.log) nur zwei zunächst nicht geschlossene Paare: Springer und Turm auf e6.

[exactf6.cpp](search/exactf6.cpp) erzeugt dafür alle realen Eröffnungspfade. Unter den 11.350 Eröffnungsverläufen bis zum ersten Schlag auf f6 gibt es 30.985 unmittelbar folgende zweite Landungen und 255.317 Zwischenzüge. Von den zunächst offenen Paaren kommen nur 34 Springerlandungen zustande (12 nach Sxf6, 12 nach Lxf6, 10 nach Dxf6). Kein Turmfall entsteht zu diesem frühen Zeitpunkt. Alle 34 Fälle sind abgesichert, die 24 ersten mit konkreten Brettstellungen und höchstens einer weiteren konkreten schwarzen Antwort vor dem Übergang zur lokalen Suche; bei den zehn Damenfällen genügt die gemeinsame reduzierte lokale Aufstellung. Das Programm prüft vor der Gruppenverwendung ausdrücklich die Gleichheit der lokalen schwarzen Aufstellung, des weißen Außenbestands und der beobachteten weißen Figur.

### g7 und h7

[earlyhit.cpp](search/earlyhit.cpp) übernimmt die feste Reihenfolge des Aufbaus bis zur ersten Landung, schlägt den Eindringling mit dem Läufer f8 beziehungsweise dem Turm h8 und setzt den ursprünglichen Aufbau bis einschließlich …Dd7 fort, sofern Weiß keinen zweiten Eindringling auf die obere Hälfte bringt. Danach gilt die bereits nachgewiesene späte Verteidigung. Bis zum vollständigen Aufbau werden sämtliche konkreten zweiten Weißlandungen gruppiert nach Aufbaustufe, erstem und zweitem Figurentyp und Zielfeld. Für eine Gruppe muss entweder eine einheitliche lokale Antwort gefunden oder jede ihrer konkreten Stellungen erfolgreich geprüft werden. Der Parameter für die zusätzliche exakte Suchtiefe beschränkt nur die Zeugensuche; er kann einen Fall niemals erfolgreich erklären, ohne eine für das gesamte Restbudget gültige Fortsetzung zu haben.

[gate4.cpp](search/gate4.cpp) prüft alternativ die geometrischen zweiten Ziele vor der Fertigstellung von …Dd7, ohne die konkrete weiße Entwicklung einzuschränken.

### d6

[d6gate.cpp](search/d6gate.cpp) zeigt die einfache Übereinstimmung der schwarzen Aufstellungen, wenn Schwarz auf die erste Landung im fünften weißen Zug sofort …Dd8xd6 spielt. Dies ergibt exakt die Aufstellung der späten Verteidigung …Dd7xd6. Für jeden Figurentyp, für den diese späte Verteidigung in beiden Turmstellungen abgeschlossen wurde, ist damit auch der frühere Rückschlag abgesichert. Für Dxd6 im vierten Zug kommt vor dem Übergang lediglich …Sf6 hinzu; die unmittelbaren zweiten Ziele sind in d6-3-4.log geprüft. Das Programm earlyd6.cpp erweitert den konkreten Aufbau für die beiden frühen Sxd6-Verläufe im dritten Zug. Für Lxd6 im fünften Zug wird stattdessen …cxd6 gewählt und auf einen Zwischenzug …Dd7 gespielt; gateD6B.log prüft alle dazugehörigen Phasen.

## 4. Neue Fluchtbedingung in Lean

[Cover.lean](lean/Cover.lean) beweist elf Sätze mit dem Lean-Kernel (Lean 4.33.1, `import Std`). Alle Axiomlisten sind in [cover.log](logs/cover.log) festgehalten. Es bleiben nur die üblichen zulässigen Axiome `propext`, `Quot.sound` und `Classical.choice`.

Sei $E$ eine Liste verschiedener Kandidaten für die letzte Abwehr eines Schachs, einschließlich der Möglichkeit, dass gar kein Schach vorliegt. Für jeden Typ $i$ seien $q_i$ die maximale Anzahl noch vorhandener weißer Außenfiguren und $m_i$ die maximale Anzahl der Kandidaten, die eine einzige solche Figur angreifen könnte. Wenn

$$
 |E| > \sum_i q_i m_i,
$$

kann wenigstens ein Kandidat nicht von einer tatsächlichen Außenzusammenstellung angegriffen sein. Es genügt, dass die Angriffsmengen alle ungültigen Kandidaten abdecken. `exists_legal` beweist diese Schlussfolgerung.

Wenn die bloße Summenschranke nicht ausreicht, werden die möglichen Angriffsmengen je Außenfigur als Liste von Wahlmöglichkeiten pro Platz modelliert. `search_complete` beweist die Vollständigkeit des einfachen Suchverfahrens. `pivot_choice`, `pivot_complete` und `legal_of_pivot_false` beweisen die Vollständigkeit beziehungsweise die Schlussfolgerung des effizienteren Verfahrens: Wähle einen noch nicht überdeckten Kandidaten, probiere alle dafür verantwortlichen Außenfiguren und streiche ihre möglicherweise überdeckten Kandidaten.

Die Implementierung `coverEscape` in [fastwide.hpp](search/fastwide.hpp) / [wide3.hpp](search/wide3.hpp) verwendet diesen Ansatz bei der letzten Landung. Sie wählt höchstens 24 lokale Kandidaten aus. Kandidaten, die von einem beobachteten weißen Eindringling oder einem möglichen äußeren Bauern bzw. König angegriffen werden, scheiden aus. Für jede mögliche äußere Stellung eines Springers, Turms, der Dame oder eines der zwei Läufertypen bildet sie eine Bitmaske der Kandidaten, die dadurch angegriffen werden könnten. Es ist konservativ, bei den Außenangriffen keine äußeren Blockierer anzunehmen und sogar mehreren hypothetischen Angreifern dasselbe Feld zu gestatten. Eine abgebrochene Suche (mehr als 2000 Verzweigungen) zählt als möglicherweise vollständige Überdeckung, nicht als Abwehrbeweis.

Hierdurch wird eine Abwehr erlaubt, deren Auswahl von der **tatsächlichen** weißen Außenstellung abhängt. Der Algorithmus beansprucht diese Eigenschaft ausschließlich für die **letzte** Landung. Für spätere Fortsetzungen wäre eine Prüfung der Lage nach der konkret gewählten Abwehr notwendig. Die Lean-Sätze beweisen die kombinatorische Regel, nicht die Geometrie, Bewegungsgenerierung oder C++-Implementierung selbst.

### Ein konkret überprüftes Beispiel aus der Suche

Das abstrakte Schalenbeispiel in [cover_example.cpp](search/cover_example.cpp) wurde bei der Prüfung der kritischen f6/e6-Damenfälle besucht. Auf e7 steht ein weißer Turm, auf f7 der schwarze König. Im weißen Außenbestand sind noch höchstens ein Turm und je ein Läufer beider Feldfarben (keine Dame, kein Springer). Die fünf möglichen lokalen Abwehren sind Sxe7, Kxe7, Kg6, Kg8 und Lxe7.

[cover_example.py](cover_example.py) berechnet die Angriffsmengen mit python-chess unabhängig neu. Ein äußerer Turm kann höchstens einen dieser fünf Abwehrkandidaten angreifen, der eine Läufertyp keinen und der andere höchstens drei. Mögliche äußere Bauern und der König erreichen keinen Kandidaten. Damit gilt $1+0+3=4<5$. Auch die vollständige simultane Maskenprüfung findet keine Überdeckung. Die alten lokalen hinreichenden Bedingungen sind für diese Schale sämtlich falsch, die neue Fluchtbedingung ist wahr.

Die Schale ist ein Beispiel aus einer überapproximierenden Suche, keine Behauptung über die Erreichbarkeit einer konkreten legalen Vollstellung.

## 5. Suchinvariante und Änderungen gegenüber dem Dreischlagnachweis

Die Begründungen für den lokalen Ansatz, die Reduktion des beobachteten Bereichs und die Zugbudgetierung stehen bereits in [ChessBlackTen/SEARCH.md](../ChessBlackTen/SEARCH.md) und [ChessBlackEleven/README.md](../ChessBlackEleven/README.md). Die früher bewiesene abstrakte Regel `ThreeStrikes.one_more initial 6 3` charakterisiert die Erweiterung von drei auf vier Schläge: Nach dem vierten Schlag können höchstens zwei schlagfreie Landungen verbleiben, und auch der vierte Schlag selbst muss sicher sein.

Die neuen Suchprogramme erweitern die bestehenden Algorithmen wie folgt.

- Die Zustände enthalten vier statt drei zulässiger Schläge; der Cache kodiert den effektiven Restvorrat `min(quota,d)`.
- [keepfast.hpp](search/keepfast.hpp) verwendet zwei Einträge je Hash-Bucket und eine verlustfreie 32-Bit-Darstellung der schwarzen Figurenfelder und des beobachteten Bereichs. Ein Treffer verlangt die genaue Übereinstimmung aller Figurbretter, des Bereichs und des Zustandskodes. Ein bloßer Hash-Treffer genügt nicht.
- [wide.hpp](search/wide.hpp) und [fastwide.hpp](search/fastwide.hpp) unterscheiden sich nur in der Cache-Implementation. Sie können einen bekannten Eindringling aus dem Beobachtungsbereich entfernen und wieder dem weißen Außenbestand zuschlagen. In diesem Fall bleibt der reale Schachzug noch erforderlich, sofern er nicht gerade schon ausgeführt wurde. Die achte Reihe wird nicht ausgeblendet. Alle schwarzen Figuren bleiben im beobachteten Bereich. Dadurch kann die lokale Rechnung eine Landung zu wenig, aber keinen Schlag auf Schwarz zu wenig zählen.
- [wide3.hpp](search/wide3.hpp) kann bis zwei bekannte weiße obere Figuren auch bei drei weiteren Landungen behalten und zusätzliche Doppelschritte schwarzer Bauern von der siebten Reihe verwenden. Der Doppelschritt ist nur zugelassen, wenn keine weiße Figur auf Reihe 5 steht und der vollständige obere Bereich beobachtet wird; en passant ist dann ausgeschlossen. Alle Wege und Zielpunkte müssen frei sein.
- Eine unveränderte obere weiße Aufstellung erfordert eine echte schwarze Antwort. Ein sicherer reversibler Zwei-Zustands-Zyklus genügt für beliebig viele Zwischenzüge. Bei kleinen Restbudgets versucht `hold` auch fortschreitende Bauernzüge, sofern am Ziel wieder dieselbe vollständige Restgarantie nachgewiesen wird. Diese zusätzliche Rekursion endet, weil der Bauernzug irreversibel vorwärts geht.
- Nach einer weißen Umwandlung vor der letzten Landung muss die Verteidigung zu einer materialunabhängigen Suchinvariante übergehen. Keine Rechnung verwendet den ursprünglichen beschränkten weißen Materialbestand nach einer unbehandelten Umwandlung.
- Die konkrete Suche in [exact4w.hpp](search/exact4w.hpp) speichert die vollständige Stellung einschließlich Rochaderechten, en passant und der Restbudgets. Sie erlaubt nur echte schwarze Züge innerhalb der oberen Hälfte und keine offenen schwarzen en-passant-Rechte. Eine nicht erfolgreiche oder abgeschnittene konkrete Suche ist kein Nachweis.

## 6. Offene Fälle und Grenzen

Für Variante A fehlen noch sechs gemeinsame Erstschlagklassen: Lxa7, Txa7, Txb7, Dxb7, Sxc6 und Txe6. Die a8-Phase kann Lxa7 durch …Txa7 gesondert absichern ([alt-8-0-3-2.log](logs/alt-8-0-3-2.log)), aber die c8-Phase ist damit nicht erledigt. Auch 44 der 58 schlagfreien Erstlandeklassen sowie große Teile der frühen Landungen bleiben unter diesem Plan offen.

Insbesondere bleibt der Weg **Txe6 …fxe6, danach Sxe6** für die volle lokale Verteidigung in Variante A offen. Auch die Suche mit zwei bekannten Eindringlingen und erweiterten Bauernzügen in [wide4.hpp](search/wide4.hpp) liefert in diesem abstrakten Fall keinen Beweis. Die b7-Experimente mit einem nachgeschalteten …Tb8 sind ebenfalls offengeblieben. Die Protokolle in `logs/` und die Option `--gaps` ermöglichen es, diese negativen Ergebnisse zu wiederholen. Sie sind **keine erzwungenen Matts** und insbesondere kein Gegenbeweis gegen R2.H2. Die Überapproximation enthält auch im realen Schach möglicherweise nicht erreichbare Außenstellungen.

Eine vollständige Beweisführung muss sämtliche ersten Landungen unter **einer** Eröffnungsstrategie abdecken, einschließlich der frühen und schlagfreien Erstlandungen. Hier ist nur die jeweils ausdrücklich genannte Teilmenge abgeschlossen. Der Dreischlagnachweis aus der vorherigen Untersuchung bleibt unverändert. Die Programme sind nicht mit den ursprünglichen Lean-Schachregeln formal verknüpft.

## 7. Nachprüfen

Die Berechnungen wurden einzeln mit GCC 14.2.0 (`-std=c++17 -O3 -march=native`) ausgeführt; die vollständige Schachsuche kann deutlich länger als die reine Prüfung der Tabellen dauern.

```sh
cd research/ChessBlackTwelve
python3 -m pip install python-chess
bash replay.sh --quick    # Prüfsummen, 11 Lean-Sätze, unabhängige Frontiere
bash replay.sh --full     # baut die C++-Programme und wiederholt die positiven Teilbeweise
bash replay.sh --gaps     # wiederholt ausgewählte offene Fälle
```

Die unabhängige [Prüfung](audit.py) benutzt python-chess 1.11.2. Sie rekonstruiert die oberen Aufstellungen, ermittelt mögliche Typ-Ziel-Paare und die realen frühen Partieverläufe, prüft die Legalität der vorgeschriebenen Eröffnungszüge, Rückschläge und Wartezüge, vergleicht die Falltabellen und kontrolliert die konkreten Ausnahmegruppen. Sie berechnet nicht selbst alle rekursiven lokalen Verteidigungsbäume. Die C++-Protokolle stammen aus den einzeln ausgeführten Rechnungen. Der vollständige zusammenhängende Lauf von `--full` wurde nicht nochmals ausgeführt. Eine eigenständige Python-Prüfung aller veröffentlichten Fallzahlen und der neue Lean-Lauf sind dokumentiert.
