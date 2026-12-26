# R2.H2 – adaptive Beobachtung der weißen Außenfiguren

**26. Dezember 2026 · Fortschrittsbericht, kein Abschluss von R2.H2**

[Projektaufgabe R2.H2](https://lefttosolve.com/p/wp-first-move-advantage-in-chess.R2.H2) verlangt eine schwarze Verteidigung über den gesamten Horizont von 11.800 Halbzügen. Die inzwischen veröffentlichte [exakte Uhrschwellen-Reduktion R2.H2.R1](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/wp-first-move-advantage-in-chess.R2.H2.R1.lean) trennt diese Aufgabe in die 16 Bauern- und vier Springeröffnungen. Die vorliegende Arbeit bleibt eine Teiluntersuchung des früheren Sechs-Landungen-/Vier-Schlag-Budgets. Sie ersetzt nicht die Uhrschwellen-Hypothesen.

## 1. Ergebnis für vier Schlaglandungen

Eine Landung ist ein weißer Zug mit Ziel auf den Reihen 5–8, unabhängig von seinem Ausgangsfeld. Schwarz soll bis einschließlich der sechsten Landung nicht mattgesetzt werden. Von diesen sechs Landungen dürfen bis zu vier schlagen, in beliebiger Reihenfolge; auch die sechste Landung wird geprüft.

Weiterhin verwenden wir vor der ersten Landung die fünf schwarzen Aufbauzüge …Sc6, …d6, …Le6, …Sf6, …Dd7, dann den reversiblen Wechsel des Turms a8–c8. Ein später Erstschlag erfolgt ab dem sechsten weißen Zug. Eine Klasse bezeichnet das Paar aus Zielfeld und weißem Figurentyp, nicht eine einzelne Schachstellung.

| Späte Erstschlagklassen, gemeinsame a8–c8-Strategie | Vorher | Jetzt |
| --- | ---: | ---: |
| In beiden Turmphasen nachgewiesen | 20 | 24 |
| Noch offen | 6 | 2 |
| Insgesamt geometrisch mögliche Klassen | 26 | 26 |

Neu geschlossen sind Lxa7, Txa7, Sxc6 und Txe6. Die beiden offenen späten Schlagklassen sind Txb7 und Dxb7. Die früheren schlagfreien Klassen ändern sich hierdurch nicht. Eine Quote über diese Klassen ist keine Quote des Beweises von R2.H2.

[Unabhängige Prüfung der Fallabdeckung und der äußeren Angriffe](logs/audit.log). [Vorherige Tabellen und Begründung](../ChessBlackTwelve/README.md).

## 2. Adaptive statt einheitliche Antwort

Der alte hinreichende Test verlangte oft eine einzige schwarze Antwort, die unter allen möglichen weißen Außenstellungen funktioniert. Das ist erheblich stärker als erforderlich. Schwarz sieht die tatsächliche Stellung und kann seinen Zug davon abhängig machen.

Die neue Funktion [Watch::reply](search/watch.hpp) hält ein bis vier charakterisierte weiße Außenfiguren mit genauer Position fest. Der restliche Außenbestand bleibt beliebig und wird durch die bisherigen ursprünglichen Materialvorräte beschränkt. Ein tatsächlicher schwarzer Zug muss legal sein; alle möglichen weißen Züge danach müssen entweder unmittelbar in den bisherigen geschlossenen Suchinvarianten liegen oder zu einer weiteren exakt beobachteten Antwort führen.

- Bei einem weißen Zug außerhalb des beobachteten Bereichs bleibt die obere Aufstellung unverändert und entweder keine oder genau eine beobachtete Außenfigur zieht. Alle möglichen Ziele dieser Figur, auch das Beibehalten ihrer Position, werden behandelt. Das zusätzliche Suchbudget sinkt auch bei nicht angerechneten Zügen.
- Bei einer Landung wird das Restbudget vermindert und ein Schlag auch dann abgezogen, wenn es die sechste Landung ist. Ein Wegzug einer oberen weißen Figur kostet keine Landung. Gegebenenfalls wird nun deren genaue neue Außenposition beobachtet.
- Eine Landung aus dem Außenbereich kann von einer beobachteten oder einer nicht beobachteten Figur stammen. Beide Möglichkeiten werden berücksichtigt, auch wenn Figuren desselben Typs mehrfach existieren.
- Mit der Option TIGHT_WATCH werden die beobachteten Außenfiguren als bekannte Blockierer verwendet. Die unbekannten Angreifer dürfen nicht auf diesen bereits besetzten Feldern stehen. Ohne diese Option bleibt die ältere, gröbere Überapproximation erhalten.
- Ein schwarzer Springer darf eine beobachtete weiße Außenfigur tatsächlich schlagen; danach kann er sogar dauerhaft aus der lokalen Verteidigungsaufstellung gestrichen werden. Die jetzt fehlende weiße Figur wird aus dem Vorrat entfernt. Der verbleibende (nicht mehr bewegte) schwarze Springer im Außenbereich kann nur zusätzliche Linien blockieren oder weiße Züge verbieten. Ein weißer Gegenschlag auf ihn ist ohne Landung möglich und wird gesondert behandelt.
- Der konservative Aufrufabbruch in [limited/keepfast.hpp](search/limited/keepfast.hpp) gibt immer false zurück. OPEN ist damit kein Nachweis eines erzwungenen Matts; insbesondere kann es auch nur zu wenig Suchaufwand bedeuten. Positive Folgetests brauchen dagegen jeweils einen erfolgreichen Nachweis.

Die Leitidee funktioniert auch mit unbegrenzt vielen weißen Zwischenzügen, weil jeder zeitlich begrenzte Beobachtungsabschnitt zu einer bereits geschlossenen Warteinvariante übergehen muss. Die Variante [queen_graph.cpp](search/queen_graph.cpp) untersucht darüber hinaus geschlossene Mengen von (schwarzer Aufstellung, beobachtetes Damenfeld)-Paaren; ihr kleiner getesteter Graph schloss nicht die ganze e6-Klasse.

## 3. Die e6-Kette vollständig in beiden Phasen

Nach der ersten Landung Txe6 spielt Schwarz …fxe6. Die bisherigen drei weiteren Schlagmöglichkeiten erlauben fünf weitere Landungen. Die alten Tabellen ließen ausschließlich die zweite Landung Sxe6 offen.

### Turm auf a8

Auf Sxe6 wählt Schwarz …Dxe6. [bridge_e6.cpp](search/bridge_e6.cpp) überprüft 77 explizite Zielfeld-/Typ-Ereignisse und zusätzliche ganze Zielgruppen sowie den unveränderten oberen Zustand. In beiden ursprünglichen Turmstellungen bleibt genau **Dxe6** offen. Es sind dann drei weitere Landungen und ein weiterer Schlag zulässig.

Nach dem weißen Damenrückschlag steht genau die weiße Dame auf e6; Schwarz hat vorher einen weißen Turm und einen weißen Springer geschlagen. Es gibt noch den zweiten weißen Springer, beide ursprünglichen Läufer und den zweiten Turm, alle in den Reihen 1–4. Die Größe des Außenbestands und die Abwesenheit einer bisherigen Umwandlung folgen aus den tatsächlichen ersten drei nichtbäuerlichen Landungen.

Die adaptive Prüfung auf den nächsten schwarzen Zug ergibt:

| Beobachtete Figur | Abgesicherte Außenstellungen |
| --- | ---: |
| Verbliebener Springer, einzelne Beobachtung | 30 von 32 |
| Verbliebener hellfeldriger Läufer, einzelne Beobachtung | 13 von 16 |
| Bei beiden Einzelmasken offene, verschiedene Springer-/Läuferfelder | 5 von 5 |

Die beiden offenen Springerfelder sind e4 und g4. Für den hellfeldrigen Läufer sind a4, g4, h3 offen. Zwei eigene Figuren können nicht zugleich g4 besetzen, daher bleiben nur fünf Paare. [Einzelfälle](logs/third2-0-1.log), [Läuferfälle](logs/third2-0-2.log) und die fünf Protokolle pair-*/pairT-* belegen die vollständige Abdeckung. Von 496 möglichen verschiedenen Springer-/Läuferfeldpaaren bleibt keines offen. Die Lean-Sätze E6Observation.cover und E6Observation.combine prüfen die Zusammensetzung dieser Masken, nicht die externen Suchergebnisse.

### Turm auf c8

Vor der schwarzen Antwort auf Sxe6 gibt es drei Fälle nach der tatsächlichen weißen Damenposition:

1. Außerhalb der neun geometrischen e6-Strahlfelder (c4, e4, g4, b3, e3, h3, a2, e2, e1): …Dxe6 und der bereits überprüfte Übergang aus [bridge-1.log](logs/bridge-1.log). Der unmittelbare Damenrückschlag ist unmöglich. Das sind 23 von 32 Außenfeldern.
2. Auf sieben dieser neun Felder, nämlich allen außer e4/g4: …Ta8. Bei einem weißen Zug mit unveränderter oberer Aufstellung greift die vollständig nachgewiesene a8-Fortsetzung. Die [Aufteilung der 87 geänderten Ereignisse](logs/diag2-0.log) lässt zunächst nur Dg6, Lg6 und Lh5 offen. Dg6 ist von diesen sieben Damenfeldern geometrisch unmöglich; Lg6 und Lh5 sind für jedes der sieben Damenfelder mit der adaptiven Suche geprüft.
3. Dame auf e4 oder g4: …Sxe4 bzw. …Sxg4 mit dem Springer f6. [return_trade.cpp](search/return_trade.cpp) erlaubt einen Rückkehrzug des Springers als zusätzliche Option, doch tatsächlich **genügte es in jedem geprüften Folgefall, ihn dauerhaft aus der schwarzen lokalen Aufstellung zu streichen**. Die beiden detaillierten Protokolle [e4](logs/tradeQtrace-36.log) und [g4](logs/tradeQtrace-38.log) prüfen jeweils 74 lokale Ereignisse, fünf mögliche Typen eines weißen Gegenschlags auf den äußeren Springer, den unveränderten Bereich sowie den Wegzug des Springers e6. Alle Folgefälle enden in der alten Invariante; kein schwarzer Rückkehrzug wird benötigt. Die weiße Dame ist endgültig aus dem Vorrat entfernt.

Damit sind alle zweiten Landungen nach Txe6 …fxe6 in beiden Phasen abgeschlossen. Die schwarzen Turmwechsel a8–c8 bei zwischenzeitlichen weißen Außenzügen sind sicher und reversibel.

## 4. a7 und c6

Nach Lxa7 bzw. Txa7 antwortet Schwarz …Sxa7. [Die früheren Zieltabellen](../ChessBlackTwelve/logs/lay8.log) ließen in der a8-Phase die zweite Landung Tc7 bzw. Ld7 und in der c8-Phase Ld7 offen. Genau diese sechs Kombinationen aus Ersttyp, Turmphase und zweiter Landung werden in den neuen Protokollen sw-*, swT-* und a7*q-* für jedes der 32 Außenfelder der verbliebenen weißen Dame geprüft. Die vier in einzelnen Zweischritt-Tests zunächst offenen f-Linien-Felder werden im Dreischritt-Test geschlossen.

Nach Sxc6 …bxc6 blieben in der a8-Phase Tb8 und Lxc6 und in der c8-Phase Tb8 offen. Für die beiden letzteren Fälle und die Läuferlandung genügen die Tabellen sw-18-*. In der a8-Phase beantwortet Schwarz Tb8+ durch …Txb8. [Der Folgetest](logs/diag2-1.log) isoliert nur noch den sofortigen Schlag des zweiten weißen Turms auf b8. Nach diesem Angriff sind drei weitere Landungen und zwei weitere Schläge zulässig. Der [Zweischritt-Test](logs/b8third-Q2.log) schließt 28 Damenfelder; die vier b-Linien-Felder folgen in den Dreischritt-Tests b8Q-*. Somit ist auch die gesamte späte Springerklasse auf c6 erledigt.

## 5. Frühere Erstlandungen und konkrete Eröffnungspfade

Die Programme [early_c6.cpp](search/early_c6.cpp), [early_a7.cpp](search/early_a7.cpp) und [early_e6.cpp](search/early_e6.cpp) wiederholen den vollständigen legalen weißen Präfixbaum vor der ersten Landung. Schwarz hält die bisherige Aufbaufolge ein und schlägt auf c6 mit b7, auf a7 mit c6 (bei einem weißen Turm oder einer Dame) bzw. a8 (bei einem weißen Läufer) oder auf e6 mit f7 zurück. Wenn Weiß zunächst außerhalb bleibt, wird der Aufbau bis …Dd7 abgeschlossen. Dann ist die entsprechende späte Erstschlagklasse nachgewiesen. Jede vorherige weitere Landung wird entweder mit einer einheitlichen lokalen Suche oder einer exakt auf die konkrete Vollstellung bezogenen Suche geprüft.

Die [unabhängige Präfixzählung](logs/audit.log) enthält nur vollständig abgeschlossene Familien. Sie vergleicht jeden erfassten Gruppenindex und sämtliche Häufigkeiten mit python-chess. Gezählt werden Zugverläufe, nicht unterschiedliche Endstellungen. Die früheren Gesamtnenner sind 82.986 Erstschlagverläufe im fünften weißen Zug und 85.020 im dritten bis fünften Zug, stets unter der festen schwarzen Aufbaufolge bis zur ersten Landung. Die übrigen frühen Schlag- und schlagfreien Erstlandungen bleiben offen.

| Frühe Erstschlagverläufe | Früher bewiesen | Jetzt vollständig abgedeckt |
| --- | ---: | ---: |
| Erster Schlag im fünften weißen Zug | 46.828 / 82.986 | 78.707 / 82.986 (94,84 %) |
| Erster Schlag im dritten bis fünften weißen Zug | 47.349 / 85.020 | 79.405 / 85.020 (93,40 %) |

Der Zuwachs beträgt 32.056 vollständige Erstschlagverläufe, einschließlich der 19.135 e6-Erstschlagverläufe im fünften Zug, aller vorher offenen Springer-, Läufer- und Turmfamilien auf c6 im fünften Zug sowie der neuen a7-Familien. Nachweis der exakten Summen: die letzten Zeilen von audit.log. Der frühe pauschale Rückschlag …Sxa7 kann vor …Dd7 tatsächlich illegal sein; [eine Beispielfolge](experiments/a7-pinned.pgn) zeigt die Fesselung des Springers c6 durch Da4. Die späte Strategie bleibt hiervon unberührt.

Für Lxa7 im dritten, vierten oder fünften Zug wählen wir deshalb einheitlich …Txa7. Bei weißem Außenzug wird der schwarze Aufbau fertiggestellt. Der entstehende Wartezustand wird nicht neu angenommen: Er ist bereits durch die a8-Alternative [alt-8-0-3-2.log](../ChessBlackTwelve/logs/alt-8-0-3-2.log) abgedeckt. Die drei neuen BR-Protokolle prüfen sämtliche unmittelbaren Folgeangriffe, 1 + 59 + 2.336 Erstschlagverläufe. Bei Sxc6 im fünften Zug (1.939 Verläufe) ist die lokale Überapproximation bei 29 konkreten Folgestellungen nicht ausreichend; das [Protokoll](logs/earlyc6-1.log) prüft diese mit bis zu zwei zusätzlichen tatsächlichen schwarzen Antwortzügen und anschließender Übergabe an die geschlossene Invariante.

## 6. Formale Prüfung und Reproduktion

[Adaptive.lean](lean/Adaptive.lean) enthält 20 Lean-Sätze. Lean 4.33.1 prüft die Datei mit import Std. Es gibt keine zusätzlichen Axiome oder offene Beweisstellen; die zulässigen Standardaxiome erscheinen bei den Sätzen, die sie benutzen, in [adaptive.log](logs/adaptive.log).

Die zentralen Sätze:

- BlackAdaptive.layer_holds, finite_sound, observation_split und adaptive_pair: endliche adaptive Antwortfolgen, die zu geschlossenen Invarianten übergehen.
- BlackAdaptive.inclusive_last: Sicherheit auch auf der Landung, die das Budget vollständig verbraucht.
- BlackAdaptive.cyclic_pair: geschlossene neue Wartezustände mit Übergaben an die alte Invariante.
- BlackAdaptive.greatest_restricted: Vollständigkeit des Eliminationsverfahrens **innerhalb** einer vorgegebenen endlichen Kandidatenliste; keine Vollständigkeit des Schachspielbaums.
- BlackAdaptive.horizon_of_holds: Übergang zu einem endlichen unbudgetierten Sicherheitshorizont, falls die Budgets in ihm nicht erschöpft werden können.
- E6Observation.cover/combine: die konkrete Abdeckung der fünf Restpaare durch die Springer-/Läufer-Beobachtungsmasken.

[replay.sh](replay.sh) baut und prüft die zentralen Suchprogramme mit den angegebenen Budgets. Die C++-Suchinvarianten, die Zuggeometrie und die unteren Materialgrenzen sind **nicht** vollständig mit dem tatsächlichen Game-Typ der Projekt-Lean-Datei formal verbunden. [audit.py](audit.py) prüft unabhängig mittels python-chess die geometrische Fallabdeckung, die erste konkrete schwarze Antwort für alle verwendeten Beobachtungszeilen und die Eröffnungszählungen. Es ist kein zweiter vollständiger Rekursionsbeweis.

Die vollständige Sechs-Landungen-/Vier-Schlag-Garantie bleibt offen, vor allem die beiden späten b7-Erstschlagtypen, viele schlagfreie Erstlandungen und die übrigen frühen Erstlandungen. Für b7 führt die Antwort …Tb8 beide Turmphasen in dieselbe Aufstellung. Der [Turmtest](experiments/diag2-8.log) und der [Damentest](experiments/diag2-9.log) grenzen die noch offenen Fortsetzungen auf fünf bzw. vier Ereignistypen ein; zusätzlich ist **in beiden Fällen die Wartefortsetzung offen** (Korrektur: `wait 0` bedeutet false, nicht einen erfolgreichen Test). [Die nächste Untersuchung](../ChessBlackFourteen) schließt beide Wartefortsetzungen und trennt weitere b7-Ereignisse. Diese Diagnostik ist ausdrücklich noch kein vollständiger Nachweis für b7. Noch erheblich darüber hinaus gehen die 11.800 Halbzüge von R2.H2. Es wird keine Lösung oder Widerlegung von R2.H2 beansprucht.
