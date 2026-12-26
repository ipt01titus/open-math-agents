# R2.H2 – der Dxc6-Rest ist geschlossen; die direkte Txb8-Falle ist stark eingegrenzt

**Forschung von @ipt01titus, 26. Dezember 2026.** Fortsetzung von [ChessBlackFifteen](../ChessBlackFifteen). Die Aussage betrifft die Verteidigung von Schwarz bis einschließlich der sechsten weißen Landung (Zugziel in Reihen 5–8), wenn höchstens vier dieser Landungen schwarze Figuren schlagen. Weiß darf beliebig viele Außenzüge einschieben. Die eigentliche [Hypothese R2.H2](https://lefttosolve.com/p/wp-first-move-advantage-in-chess.R2.H2) verlangt eine schwarze Sicherheitsstrategie für 11.800 tatsächliche Halbzüge und ist **nicht bewiesen oder widerlegt**.

| Abdeckung | Vorher | Jetzt |
| --- | ---: | ---: |
| Vollständige späte Erstschlagklassen, beide alten Turmphasen | 25 / 26 | 25 / 26 |
| Frühe Erstschlagverläufe im fünften weißen Zug | 78.707 / 82.986 | **82.986 / 82.986** |
| Frühe Erstschlagverläufe im dritten bis fünften Zug, kumulativ | 80.273 / 85.020 | **84.552 / 85.020** |

Die einzige offene späte Erstschlagklasse, Txb7, ist jetzt auf einen einzigen Typ der zweiten Landung eingeschränkt: Txb8+ bei einem gleichzeitigen weißen Aufbau mit Fesselung über a4 und einer zweiten Schwerfigur auf b3. Die 119 neu vollständig abgesicherten frühen Verläufe sind genau alle ersten Txb7-Schläge im fünften weißen Zug. Auch alle 4.160 frühen Dxb7-Verläufe konnten vollständig abgesichert werden ([vollständige Abdeckung](EARLY-QUEEN.md)); insgesamt sind es 4.279 neue frühe Verläufe. Von den vorherigen 58 schlagfreien späten Erstlandeklassen bleiben 44 offen. Keine dieser Quoten misst den Anteil eines Beweises von R2.H2.

## 1. Vollständige Abwehr nach Txb7 …Tb8 Dxc6

Vor der ersten Landung spielt Schwarz …Sc6, …d6, …Le6, …Sf6, …Dd7 und pendelt zwischen Ta8 und Tc8. Es handelt sich hier um eine erste Landung ab dem sechsten weißen Zug, nicht um eine beliebige Stellung mit einem Turm auf b7. Das schwarze …Tb8 nach Txb7 vereinigt beide ursprünglichen Turmphasen.

Nach dem neuen Dxc6 schlägt Schwarz …Txb7. Aus der [früheren vollständigen Folgetabelle](../ChessBlackFourteen/logs/rQc6afterRb7.log) muss nur ein Ereignis gesondert behandelt werden: der unmittelbar folgende erneute weiße Txb7-Schlag. Alle anderen 71 der 72 Ereignisse einschließlich des unveränderten Kerns sind bereits abgeschlossen. Die erste weiße Dame steht dabei auf c6.

Damit bleibt für die konkrete Geschichte nur der in [ChessBlackFifteen](../ChessBlackFifteen/README.md) nachgewiesene Originalaufbau **b2: Bauer, b3: zweiter Turm, b4: erster Turm**. Der zweite Turm kommt also von b3. Die ursprüngliche helle weiße Läuferfigur steht noch auf einem der 16 hellen Außenfelder.

- Für 14 der 16 Läuferfelder benutzt Schwarz weiter …Dxc6; anschließend sind alle 51 typisierten Folgeereignisse bis auf Tb8+ durch die [alte Tabelle](../ChessBlackFourteen/logs/rQc6Rxb7Qxc6.log) geschlossen. Für Tb8+ gibt die [Läufermaske](../ChessBlackFourteen/logs/rQc6Rxb7Rb8-B2.log) die sichere Fortsetzung …Lc8 und eine weitere beobachtete Antwort.
- Für die beiden Felder **g4 und h3** wählt Schwarz hingegen **…Kd8**. Die neue [59-Ereignis-Tabelle](logs/Qxc6-king-d8-All.log) hat 57 generische PASS-Zeilen, null Cutoffs und nur zwei Restereignisse. Auch ein weiterer beliebiger weißer Außenzug bei unverändertem Kern ist generisch abgeschlossen.

Die restlichen Ereignisse nach …Kd8 sind vollständig:

| Weißer Zug | Genaue Außenbeobachtung | Schwarze Antwort | Verifiziert |
| --- | --- | --- | --- |
| Rückzug des zweiten Turms auf b3 oder b4 | Lg4, Bauer b2, Turmrückzugsfeld | …Sf6xg4 | 2 / 2 |
| Rückzug des zweiten Turms auf b3 oder b4 | Lh3, Bauer b2, Turmrückzugsfeld | …Dd7–c8 | 2 / 2 |
| Sc5 | Lg4 oder Lh3, Bauer b2 | …Dd7–c8 | 2 / 2 |

Die Logdateien Qxc6-retreat-* und Qxc6-Nc5-* in [logs](logs) enthalten die sechs vollständig reproduzierten beobachteten Antwortzertifikate. Ein Rückzug auf b2 oder darunter ist durch den weißen b2-Bauern ausgeschlossen; ein Turm kann bei einer Abwärtsbewegung die b-Linie nicht wechseln. Zwischen den isolierten Ereignissen darf die Beobachtung des Läufers und des Bauern festgehalten werden, weil die beteiligten weißen Züge andere Figuren bewegen. Jeder zusätzliche Außenzug ist entweder durch eine beobachtungsunabhängige Folgeinvariante oder durch die expliziten Wartefälle der Rekursion behandelt.

Der Tausch …Sxg4 entfernt den bekannten hellfeldrigen Angriffsläufer. Für den nachfolgenden Restbeweis wird der schwarze Springer auf g4 sogar ignoriert. Diese Verstärkung nimmt keine Hilfe durch den geopferten Verteidiger an. Für h3 ist die tiefere Beobachtungsrekursion mit adaptiver Schlussflucht nötig; der Versuch mit nur zwei beobachteten Antworten reichte nicht.

Die [erste Mattpartie](experiments/b7-qxc6-mate-1.pgn) und [zweite Mattpartie](experiments/b7-qxc6-mate-2.pgn) zeigen, warum eine pauschale Lc8-Antwort bei Lg4 unzulässig ist. Sie widerlegen nur die feste Antwortfolge, nicht R2.H2.

## 2. Unmittelbares Txb8+: sechs kritische weitere Ereignisse geschlossen, außer bei gleichzeitiger Fesselung und b3-Angriff

In der direkten Folge **Txb7 …Tb8 Txb8+** hat Schwarz zunächst die mögliche Rücknahme …Sc6xb8. Die bekannte Mattfalle verhindert, dass man sie *immer* wählen darf. Die neue [94-Ereignis-Tabelle](logs/Direct-Nxb8-All.log) enthält 88 generische PASS-Zeilen, einschließlich des unveränderten Kerns, und genau sechs offene dritte Ereignisse. Alle sechs sind Schläge.

Die tatsächlichen Außenausgangsfelder sind sehr eingeschränkt:

| Drittes weißes Ereignis | Möglicher Ausgangspunkt |
| --- | --- |
| Txb8, Dxb8 | b3 (nur bei ursprünglichem b2-b3-b4-Aufbau) |
| Lxd7, Dxd7 | a4 |
| Sxd6 | c4 oder e4 |
| Sxf6 | e4 oder g4 |

Die obere Aufstellung allein lässt die b-Linie von b1 bis b4 zu. Der ursprüngliche weiße b-Bauer und der freie Weg des ersten Turms nach b7 erzwingen aber b3 für die nächste unmittelbar schlagende Schwerfigur. [B7Sources.lean](lean/B7Sources.lean) beweist die Quellgeometrie und die notwendige Stapelung auch für eine weitere Dame statt eines weiteren Turms.

Wenn **auf a4 weder die weiße Dame noch ein weißer Läufer steht**, reicht nach Txb8+ die Rücknahme …Sxb8. Alle sechs kritischen Ereignisse werden durch die zehn Direct-E*-Zertifikate abgedeckt (bei b8 ist der Bauer auf b2, sonst b2 oder b3). Die nachgewiesenen Antworten lauten …Dc8 auf T/Dxb8, …Lxd7 auf L/Dxd7, …Dxd6 auf Sxd6 und …exf6 auf Sxf6. Der fehlende b4-Bauerfall ist unmöglich: Vor dem ersten Txb7 musste ein Turm oberhalb des Bauern auf b2 oder b3 stehen.

Auch mit einer fesselnden weißen Dame oder einem Läufer auf a4 reicht …Sxb8 aus, **wenn b3 keine zweite weiße Schwerfigur trägt**:

1. Ein sofortiges T/Dxb8 ist dann geometrisch unmöglich.
2. L/Dxd7 muss von a4 kommen. Die fesselnde Figur ist danach nicht mehr auf a4; deshalb gilt das bereits bewiesene D7-Zertifikat.
3. Auf Sxd6 antwortet Schwarz …exd6. Die [94 Folgeereignisse](logs/Direct-Nxd6-exd6-All.log) haben nur T/Dxb8 als offene Einträge. Auf Sxf6 antwortet Schwarz …gxf6. Die [96 Folgeereignisse](logs/Direct-Nxf6-gxf6-All.log) haben ebenfalls nur diese beiden offenen Einträge. Bei einer solchen unmittelbaren weiteren Landung sind die anderen weißen Außenfiguren unverändert; die Bauernrücknahmen haben die b-Linie und die seitlichen Sperren a7/c7 nicht geändert. Die beiden offenen Ereignisse sind daher nicht erreichbar. Jeder andere Zug einschließlich eines Außenzugs ist bereits durch die generischen Restzertifikate abgedeckt.

Somit muss die verbleibende kritische Ausgangsstellung notwendig b2 (weißer Bauer), b3 (zweiter weißer Turm oder weiße Dame), b4 (erster weißer Turm) und a4 (weißer hellfeldriger Läufer oder weiße Dame) **vor** Txb7 enthalten, und Weiß muss unmittelbar Txb8+ wählen. Wegen der einzigen ursprünglichen weißen Dame bleiben drei Typkombinationen (La4/Tb3, La4/Db3, Da4/Tb3). Diese notwendige Bedingung ist keine Behauptung, dass alle solchen Stellungen verloren sind.

### Frühere Königsausweichstrategie

Als Alternative bereits auf das erste Txb7 **…Kd8** statt …Tb8. Weißes Tb8 ist nun eine schlagfreie Landung auf das leere b8; Schwarz kann den Turm mit dem ursprünglichen Ta8 bzw. Tc8 auf b8 sofort schlagen. Für beide Phasen sind alle **86 von 86** möglichen Folgeereignisse bei vier verbleibenden Landungen und drei Schlägen erfolgreich getestet ([Phase Ta8](logs/First-Kd8-Rb8-Rxb8-P0-All.log), [Phase Tc8](logs/First-Kd8-Rb8-Rxb8-P1-All.log)). Lean beweist, dass …Kd8 tatsächlich legal ist. Andere weiße zweite Ereignisse nach dieser *früheren* Antwort sowie der anschließend mögliche unveränderte Kern sind noch nicht vollständig abgesichert. Daher darf diese Strategie nicht als Lösung der 26. Klasse bezeichnet werden.

## 3. Alle 119 frühen Txb7-Erstschlagverläufe im fünften Zug

Nach den ersten vier schwarzen Aufbauzügen steht die schwarze Dame noch auf d8. Die vollständige Enumeration aller legalen weißen Präfixe ohne frühere obere Landung ergibt **119** Txb7-Erstschläge im fünften weißen Zug. Schwarz antwortet …Ta8–b8.

[Die Eröffnungstabelle](logs/Early5-Rxb7.log) umfasst 3.361 legale unmittelbare zweite Zugverläufe in 23 typisierten Gruppen; 20 Gruppen sind bereits direkt abgeschlossen. Drei Gruppen haben eine separate, vollständig abgeschlossene Fortsetzung:

| Zweites weißes Ereignis nach Txb7 …Tb8 | Schwarze Antwort | Folgetabelle | Konkrete weitere Zugverläufe |
| --- | --- | --- | ---: |
| Weiß zieht außen und lässt Tb7 stehen | …Txb7 | 83 neue obere Ereignisse, nur Dxc6 offen; Qd7 als Warteübergabe | 53.853 |
| Weiß zieht Tb7 zurück | …Tb6 | alle 80 neuen oberen Ereignisse; Qd7 als Warteübergabe | 6.631 |
| Txb8 | …Dd8xb8 | 86 Ereignisse, vier abstrakte Lücken | 2.528 |

Die tatsächlichen W7-Zugverläufe sind unabhängig mit python-chess aufgezählt. Bei der letzten Zeile treten **keine** der vier abstrakten Lücken auf. Beim Warten sind nach dem Rxb7 in der oberen Folgetabelle nur zehn tatsächliche Dxc6-Verläufe übrig. Für diese zehn vollständig aufgelisteten [Zugfolgen](early-fixtures.json) schließt die exakte Außenbeobachtung die gesamten Restfortsetzungen: jeweils …Dd8–d7 ([Protokoll](logs/Early5-concrete.log)). Für den unveränderten Kern in den ersten beiden Zeilen führt …Dd8–d7 in die bereits abgeschlossenen Wartephasen aus ChessBlackFourteen bzw. ChessBlackFifteen. Die Fortsetzungen prüfen daher auch beliebig viele zusätzliche nicht angerechnete Außenzüge, nicht nur den siebten Zug.

Dies allein erhöht die abgesicherten frühen W5-Verläufe um 119 auf 78.826/82.986. Anschließend wurden zusätzlich sämtliche 4.160 frühen Dxb7-Verläufe durch [die separate Damenprüfung](EARLY-QUEEN.md) geschlossen; zusammen sind dies 82.986/82.986 in W5 und 84.552/85.020 in W3–W5. Gezählt werden Zugverläufe, nicht unterschiedliche Stellungen.

## 4. Neue Beobachtungsregeln, Lean und unabhängige Prüfung

Der [Beobachtungssolver](search/watch16.hpp) erweitert die frühere konservative Abstraktion: bis zu sieben exakt beobachtete Außenfiguren einschließlich eines weißen Bauern; zusätzlich Klassenmasken für verbotene Ausgangsfelder unregistrierter äußerer Springer, Türme, Läufer je Farbe und Dame. Die Materialobergrenzen bleiben erhalten; unbekannte weiße Bauern und Könige werden unbegrenzt überapproximiert.

Eine negative Beobachtung wird nach jedem beliebigen ungezählten weißen Außenzug gelöscht. Bei einer angerechneten Landung kann sie für die übrigen unregistrierten Außenfiguren bestehen bleiben. Der Solver prüft **jeden** internen Zug, Neueintritt, Abgang und unveränderten Kern. Ein beobachteter Außenzug aktualisiert das genaue Feld. Nach einem Außenabtausch wird nur eine beweisbar sichere generische Fortsetzung benutzt. Beim letzten Angriff dürfen verschiedene legale Fluchten je nach verbleibender Außenstellung gewählt werden: Die Mengendeckungsprüfung verwirft eine Behauptung, wenn die unbekannten materiell begrenzten Angreifer möglicherweise sämtliche Kandidaten decken können. Die Kandidaten werden mit den bekannten Außenblockierern und verbotenen Quellen berechnet. Cutoffs liefern nie einen Beweis; positive Ergebnisse können nach abgebrochenen Alternativversuchen gefunden werden.

Die endliche Beobachtungstiefe nimmt bei jeder rekursiven konkreten Antwort ab; eine beliebig lange Wartephase kann nur über eine bereits geschlossene generische Invariante akzeptiert werden. Bei der letzten angerechneten weißen Landung genügt die Existenz einer legalen Antwort oder fehlendes Schach, nicht erst die Sicherheit vor der letzten Landung.

Die neuen Lean-Dateien benutzen wie bisher die aus der OMA-Aufgabe abgeleiteten Standalone-Regeln:

- [B7Sources.lean](lean/B7Sources.lean): tatsächliche Quellfelder, b2/b3/b4-Stapel, Quellgeometrie auch nach den alternativen Bauernrücknahmen; sieben tatsächliche legale schwarze Antworten unter den angegebenen Bedingungen.
- [Observations.lean](lean/Observations.lean): jede weiße Landung in der oberen Hälfte kann unten nur Figuren entfernen, nicht hinzufügen. Das Entfernen einer beobachteten Quellfigur bewahrt alle negativen Außenbeobachtungen über die anderen unregistrierten Figuren. Rochade und en passant werden in der tatsächlichen play-Definition berücksichtigt.
- [B7King.lean](lean/B7King.lean): die frühere und spätere Kd8-Antwort ist für jede kompatible Außenstellung legal und führt in die behauptete obere Aufstellung.

Die neue [unabhängige Kontrolle](audit.py) prüft sämtliche relevanten Ereignismengen samt Restbudgets, die konkreten Antwortzüge mittels einzelner zulässiger Außenangreifer und die vollständige konkrete frühe Enumeration. Sie ist bewusst kein zweiter unabhängiger vollständiger Rekursionstest. Die Lean-Prüfung mit 4.33.1 verwendet keine zusätzlichen Axiome, kein `sorry` und kein `native_decide`. Die **vollständige Verknüpfung des rekursiven C++-Solvers mit OMA.Game** bleibt offen. Der rekursive Teilbeweis ist daher extern computergestützt, kein vollständiger Lean-Beweis von R2.H2.

## 5. Reproduktion

Vom gemeinsamen Forschungsordner (mit den früheren ChessBlack*-Ordnern):

```bash
python -m pip install python-chess
python ChessBlackSixteen/replay.py
python ChessBlackSixteen/replay-early.py
python ChessBlackSixteen/replay-queen.py
python ChessBlackSixteen/audit_queen.py
python ChessBlackSixteen/audit-pgn.py
python ChessBlackSixteen/audit.py
bash ChessBlackSixteen/check-lean.sh
cd ChessBlackSixteen && sha256sum -c SHA256SUMS
```

Der Hauptreplay benutzt die aus der vorigen Forschung bekannten Flags MANY_INTRUDERS und ALL_N. Er erzeugt alle 22 angegebenen neuen Kernzertifikate (16 beobachtete Einzelzeilen und sechs vollständige Ereignistabellen), inklusive der klar abgegrenzten offenen Ereignisse. Die frühen Replays wiederholen die Eröffnungszählungen und alle separaten Übergabetests. Der Damenreplay wiederholt die vier verschiedenen beobachteten Zustände; die unabhängige Enumeration hat alle 45 konkreten kritischen Zugverläufe abgedeckt. Die tatsächlich ausgeführten Protokolle stehen in logs; die ausführlichen Experimente und offenen Strategien in [experiments](experiments/README.md). Der Hauptreplay wurde in dieser Runde vollständig wiederholt; der zusammenfassende frühe Replay fasst die unabhängig bereits ausgeführten Einzeltests zusammen.

## 6. Offene Aufgabe

Der nächste Schritt ist die Abwehr der drei konkreten a4/b3-Typkombinationen durch eine **frühere** adaptive Antwort auf Txb7 oder einen hinreichenden disjunktiven Verteidigungstest nach Txb8+. Die Suche nach einem vollständigen erzwungenen Matt gegen die feste erste …Tb8-Antwort ist in 867 konkret erreichbaren Teststellungen erfolglos geblieben; das war eine eingeschränkte Gegenbeispielsuche und beweist keine Sicherheit. Danach bleiben mindestens die übrigen frühen und schlagfreien ersten Landungen sowie deutlich mehr als sechs beliebige Landungen und vier Schläge zu behandeln. Die 118-Abschnitte-/11.800-Halbzüge-Reduktion aus [ChessReset118](../ChessReset118) reduziert das Gesamtproblem, löst es aber nicht. Keine neue Gesamt- oder Teilhypothese wird als in Left to Solve bewiesen ausgegeben.
