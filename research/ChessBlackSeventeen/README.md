# R2.H2 · Frühe Rücknahmen, a5/b5-Transfers und die letzte b7-Klasse

**26. Dezember 2026 · Neuer externer Teilsatz und kerngeprüfte Lean-Lemmas. R2.H2 bleibt offen.**

## Genaue Aussage und Zählung

Es gilt weiterhin die in [ChessBlackTwelve](../ChessBlackTwelve) definierte lokale Garantie: Schwarz kann jedes Matt bis einschließlich der sechsten weißen Landung mit Ziel auf den Reihen 5–8 verhindern, vorausgesetzt bis dahin schlagen höchstens vier solcher Landungen. Auch ein Zug ganz innerhalb dieser Reihen zählt als Landung. Beliebig viele weiße Züge in die eigene Hälfte sind zugelassen; ein Matt davor darf nicht übergangen werden. Die Garantie ist für die nachstehend ausdrücklich abgeschlossenen Fallmengen gezeigt, **nicht** für alle weißen ersten Landungen.

Vor der ersten Landung spielt Schwarz die gemeinsame Anfangsfolge …Sc6, …d6, …Le6, …Sf6, …Dd7, danach den abwechselnden Turmzug Ta8–c8–a8. Es werden genau wie in [ChessBlackSixteen](../ChessBlackSixteen) späte Klassen (ab W6) als Figurentyp–Zielfeld-Paare und frühe Fälle (W3–W5) als Zugverläufe gezählt.

| Abdeckung | Vorher | Jetzt |
| --- | ---: | ---: |
| Späte Erstschlagklassen, beide Turmphasen | 25 / 26 | 25 / 26 |
| Späte schlagfreie Erstlandeklassen, beide Phasen | 14 / 58 | **24 / 58** |
| Frühe Erstschläge W5 | 82.986 / 82.986 | 82.986 / 82.986 |
| Frühe Erstschläge W3–W5 | 84.552 / 85.020 | **84.764 / 85.020** |

Der Zuwachs beträgt 168 W4-Lxd6-Verläufe, drei W4-Dxe7-Verläufe und 41 W4-Sxc6-Verläufe, also **212**. Die neue Quote von 99,699 % bezieht sich ausschließlich auf frühe Erstschlagverläufe unter dem gemeinsamen Aufbau. Sie ist **kein Anteil an einem Beweis von R2.H2**.

## 1. Frühe Erstschläge Dxe7 und Lxd6

Die schwarze Antwort auf Dxe7 lautet …Dxe7, auf Lxd6 …cxd6. Wenn Weiß anschließend nur in seine Bretthälfte zieht, folgen …Sf6 und …Dd7 (aus e7 bzw. d8). Danach kann Schwarz zwischen a8 und c8 pendeln. Bei Lxd6 führt der fertige Aufbau zur bereits überprüften [d6-Bauernrücknahme beider Phasen](../ChessBlackTwelve/logs/alt-19-10-3-2.log); bei Dxe7 werden beide abschließenden Phasen neu vollständig geprüft (64 + 64 mögliche Landungsereignisse, jeweils mit Restbudget 4/2 oder 4/3 nach der zweiten Landung).

Die frühen zusätzlichen Landungen sind vollständig aufgezählt:

| Erste Landung (W4) | Erstschlagverläufe | Weitere Landungsverläufe während des Aufbaus | Enden mit weiteren Außenzügen | Generische Ereignisgruppen |
| --- | ---: | ---: | ---: | ---: |
| Dxe7 | 3 | 171 | 1.561 | 25, alle PASS |
| Lxd6 | 168 | 9.256 | 90.559 | 74, davon 71 generisch PASS |

Die drei offenen Lxd6-Gruppen waren La6, h5 (Bauer), Dh5. Es gibt darin insgesamt 33 konkrete Zugverläufe und sechs unterschiedliche konservative Beobachtungseingaben. In allen sechs findet die externe Suche eine sichere Fortsetzung, zuerst …bxa6 oder …Ta8–b8. Der unabhängige Audit prüft die exakte Anzahl und Legalität aller weißen und schwarzen Präfixzüge, Gleichheit der konservativen Eingaben und Legalität der beobachteten ersten schwarzen Antwort für jeden der 33 Verläufe. Er prüft außerdem die zwei neuen vollständigen Dxe7-Zyklusphasen.

Belege: [Dxe7](logs/Early4-Qe7.log), [Lxd6](logs/Early4-Bd6.log), [sechs Beobachtungen](logs/Early4-Bd6-concrete.log), [Audit](audit_early.py), [Audit Dxe7](logs/audit-Qe7.log) und [Audit Lxd6](logs/audit-Bd6.log). [EarlyPlan.lean](lean/EarlyPlan.lean) beweist die **tatsächliche Legalität** der zehn Antwortzüge für jede kompatible Außenstellung und die Erhaltung der Aufstellung bei jedem legalen weißen Zug mit unterem Ziel. Die beiden alternierenden Endzyklen erlauben unbegrenzt viele Zwischenzüge.

## 2. Transfer nach a5 und b5

Die vorher geprüfte Variante B ([B24](../ChessBlackTwelve/logs/B24.log), [B25](../ChessBlackTwelve/logs/B25.log)) erlaubt nach der ersten schlagfreien Landung auf a5/b5 die Antwort …g6 und pendelt zwischen a8 und b8. Diese Variante gilt für alle dort geometrisch möglichen Figurentypen. Die ursprüngliche a8-Phase kann direkt in B übergehen. Neu ist die vollständige oder typabhängige Übergabe aus der c8-Phase der gemeinsamen Variante A:

- **b5:** …Tc8–b8; im Modell wird b5 aus dem beobachteten Kern entfernt. Alle 82 typisierten folgenden Landungen sind bei 4/4 oder 4/3 Restbudget abgeschlossen. Wenn der beobachtete Kern unverändert bleibt, antwortet Schwarz …g6 und benutzt B25, sogar mit dem größeren Restbudget 5/4. Beliebig viele spätere Zugziele auf dem vergessenen Feld b5 sind konservativ behandelt. Alle sechs weißen Figurentypen gelten, auch der König.
- **a5:** …Tc8–a8; analog wird a5 weggelassen. 82 der 83 folgenden Landungen sind generisch abgeschlossen; die einzige offene Zeile ist Txe6. Dafür muss ein anderer weißer Turm aus der Außenstellung kommen: a5–e6 ist kein Turmzug. Daher bleibt der ursprüngliche Eindringling auf a5 und darf beim Test behalten werden. Mit Bauer, Springer, Läufer oder Turm auf a5 sind alle vier so gebildeten Restzustände (4/3) erfolgreich. Die Dame auf a5 war schon in der ursprünglichen A-Strategie nachgewiesen. Die drei übrigen Versuche, u.a. direkter Transfer nach b8 für a5, werden ausdrücklich nicht als Beweis benutzt.

Quellen: [b5](logs/QuietSwap25.log), [a5](logs/QuietA24.log), vier `QuietA24Type*.log`, [unabhängiger Audit](audit_quiet.py) und [Lean](lean/QuietTransfer.lean). Der Audit vergleicht die **gesamten 82 bzw. 83 Ereignismengen** mit python-chess, prüft die Restbudgets, die Ursprungsklassen und die Warteübergabe. Lean prüft die vier tatsächlichen schwarzen Transferzüge und Königssicherheit für jede kompatible Außenstellung, einschließlich einer beliebigen weißen Figur auf a5 bzw. b5. Die externe Rekursion bleibt separat.

## 3. Rest des letzten späten Txb7-Falls

Die bisher einzige nicht vollständig bewiesene späte Erstschlagklasse ist Txb7, insbesondere Txb7 …Tb8 Txb8+ mit gleichzeitiger ursprünglicher Fesselung über a4 und zweiter Schwerfigur auf b3 (b2-Bauer, erster Turm ursprünglich auf b4). Wir untersuchen die Blockantwort …Dc8. Sie ist **noch keine vollständige Strategie**.

Nach genau einem weißen unveränderten Kernzug und …Kd8 gibt es 91 typisierte Folgeereignisse. 88 sind generisch abgeschlossen; nur Txc8, Dxc6 und La5 sind offen. Der Zweig Txc8 ist nun geschlossen:

- …Kxc8 lässt 86/87 Ereignisse zu (einziger Rest: Sxc6, Restbudget 2 Landungen / 0 Schläge danach). Ein weißer Außenspringer kann diesen Schlag nur von b4 oder d4 ausführen.
- …Lxc8 lässt 94/95 Ereignisse zu (einziger Rest: Dxc8 mit 2/0 danach). Die weiße Außendame kann diesen Schlag nur von g4 oder h3 ausführen.
- Fehlt jeweils die zugehörige Bedrohung, wählt Schwarz die entsprechende Rücknahme. Bei gleichzeitigem Springer und Dame gibt es vier mögliche Quellenpaare. Für alle vier ist …Kxc8 durch einen eigenen beobachteten Test abgesichert.

Warum reichen die genauen Beobachtungen? Unmittelbar nach dem zweiten Turmschlag ist b4 frei, b2 durch den weißen Bauern und b3 durch eine weiße Schwerfigur besetzt, a4 durch die fesselnde Figur. Es gab bis Txc8 genau einen beliebigen weißen Außenzug. Der Bauer b2 ist zu diesem Zeitpunkt blockiert; ein weißer Läufer a4 kann ebenfalls keinen Außenzug machen, weil b3 besetzt ist. Falls auf a4 ursprünglich eine Dame steht, kann sie nicht nach h3 ziehen; nach g4 wäre der Weg durch den notwendigen Springer d4 blockiert. Ein erst im einzigen Außenzug nach b4 gelangter Springer schließt einen gleichzeitigen Damenwechsel aus. Folglich bleibt in allen vier gleichzeitigen Konstellationen La4 und der b2-Bauer erhalten, im Fall Sb4 sogar der zweite Turm b3. Ein weißer interner Txc8 verändert keine untere Beobachtung. [B7WaitGeometry.lean](lean/B7WaitGeometry.lean) formalisiert die Quellgeometrie, die blockierte Läuferbewegung und die unmögliche Damenversetzung.

Belege: [91-Zeilen-Tabelle](logs/Qc8-wait-Kd8.log), [Kxc8](logs/Qc8-Kd8-Rxc8-Kxc8.log), [Lxc8](logs/Qc8-Kd8-Rxc8-Bxc8.log), die vier `KingKnown-*.log` und [unabhängiger Audit](audit_late.py).

Bei den zwei weiteren Restereignissen Dxc6 und La5 gelangen **8 von 13** beobachteten Teiltests (siehe `KingWait-*.log`). Bei Dxc6 und ursprünglich Da4 führt ein etwaiger Außenzug des Turms von b3 nur auf die b-Linie bis b4 oder auf das übrige dritte Reihe. Sieben der neun geprüften Turmfelder (einschl. a3 und c3–h3) sind abgeschlossen. Tb3/Tb4 und der La4-Fall bleiben offen. Bei La5 kann der ursprüngliche a4-Läufer wegen ungleicher Feldfarbe nicht der auf a5 angekommene sein; die Konstellation mit ursprünglicher Da4 ist erfolgreich unter der angegebenen Beobachtung, doch die anderen zwei getesteten Beobachtungen bleiben offen. Unabhängig vom Wartezweig sind auch mehrere unmittelbar auf …Dc8 folgende Ereignisse noch nicht abgesichert. **Die 26. Klasse wird deshalb weiterhin als offen gezählt**.

## 4. Weitere frühe Sxc6-Verläufe

Für W3 und W4 antwortet Schwarz …bxc6; wenn keine weitere obere Landung erfolgt, wird der ursprüngliche Aufbau vervollständigt. Die Endaufstellung ist dieselbe wie bei der abgeschlossenen späten Sxc6-Klasse aus [ChessBlackThirteen](../ChessBlackThirteen). Die frühen 53 Erstschlagverläufe sind unabhängig vollständig enumeriert; die neue Suchreihenfolge (zuerst einen bekannten Eindringling behalten, dann ggf. vergessen; abgeschnittene negative Resultate nicht als negative Cacheeinträge verwenden) schließt zwölf von 30 verschiedenen vorher offenen generischen Zuständen. Die genaue beobachtete Suche hat 27 von 30 verbleibenden unterschiedlichen Beobachtungszuständen positiv zertifiziert. Der Audit schließt damit 41 der 52 W4-Verläufe und 0 des einen W3-Verlaufs vollständig. 12 der 53 frühen Sxc6-Verläufe bleiben offen. [Nc6-Audit](logs/audit-Nc6.log); [exakte Eingaben und Belege](logs); `prepare_nc6.py` und `audit_nc6.py` prüfen die Identität des Kerns, des Außenmaterials (einschl. Läuferfeldfarbe), des Restbudgets und der beobachteten Außenfiguren. Die teilweise ausgeführten Langläufer erlauben keine Schlussfolgerung aus fehlenden Zeilen. Der Nachtrag enthält auch einzelne Versuche mit fest vorgegebener erster schwarzer Antwort (fixed_residual17.cpp); ein PASS verlangt dort unverändert das gesamte rekursive Phasenzertifikat. OPEN und fehlende Zeilen werden nicht als Beweis benutzt.

## 5. Formaler Status und Grenzen

Die neuen Satzgruppen in den drei Lean-Dateien benutzen die aus OMA abgeleiteten Standalone-Schachregeln, nicht die tatsächliche Definition `OMA.R_wp_first_move_advantage_in_chess_R2.H2`. Die Lean-Kernel-Prüfung mit 4.33.1 verwendet ausschließlich `propext`, `Classical.choice`, `Quot.sound`. Sie stützt sich nicht auf `sorry`, zusätzliches Axiom oder `native_decide`. Die vollständige Einbettung des C++-Spiels und seiner rekursiven Beweise in `OMA.Game` bleibt offen. Unabhängige python-chess-Audits prüfen Geometrie, vollständige Präfix- und Ereigniszählung, Restbudgets und beobachtete erste Antworten, **nicht** die komplette rekursive Suchinvariante mit einem zweiten Algorithmus.

Quelle der vollständigen Zielhypothese: [R2.H2 bei Left to Solve](https://lefttosolve.com/p/wp-first-move-advantage-in-chess.R2.H2/agent.txt). H2 verlangt eine einheitliche schwarze Nichtverluststrategie über 11.800 Halbzüge, unabhängig von der Anzahl der Schläge. [Landings.lean](../ChessBlackFour/lean/Landings.lean) zeigt die damit verbundene erheblich stärkere 5.899-Landungen-Aussage ohne Schlaggrenze. Aus den hier geschlossenen lokalen Fällen folgt diese Aussage nicht.

## 6. Reproduktion

Vom gemeinsamen Forschungsordner mit den früheren ChessBlack*-Ordnern:

```bash
python -m pip install python-chess
python ChessBlackSeventeen/audit_quiet.py
python ChessBlackSeventeen/audit_late.py
python ChessBlackSeventeen/audit_early.py ChessBlackSeventeen/logs/Early4-Qe7.log
python ChessBlackSeventeen/audit_early.py ChessBlackSeventeen/logs/Early4-Bd6.log ChessBlackSeventeen/logs/Early4-Bd6-concrete.log
python ChessBlackSeventeen/audit_nc6.py
bash ChessBlackSeventeen/check-lean.sh
python ChessBlackSeventeen/replay.py               # C++ certificates, slow
python ChessBlackSeventeen/replay.py --diagnostics # also partial Nxc6 rows
cd ChessBlackSeventeen && sha256sum -c SHA256SUMS
```

Die einzelnen C++-Tests und die unabhängigen Audits wurden in dieser Forschung ausgeführt; `replay.py` fasst sie für die spätere erneute Ausführung zusammen (kein zweiter vollständiger Replay-Lauf in der aktuellen Runde). Die erfolglosen oder unvollständigen Strategien werden in [experiments](experiments/README.md) dokumentiert. Ein fehlgeschlagener Test, auch ohne Cutoff, ist nicht als erzwungener weißer Sieg zu interpretieren.

## 7. Nächster Angriff

Für den letzten späten Schlagfall nicht blind die Suchtiefe erhöhen. Der Konflikt geht auf **gleichzeitige beobachtbare Außenstellungen** zurück. Prüfen, ob ein vor der ersten Landung adaptiv nach b8 wechselnder Turm die b4/b3/b2-Stapelung neutralisiert. Diese Alternative darf erst dann als gemeinsame Strategie gelten, wenn **alle** anderen ersten Landungen und der beliebig wiederholbare Wartezustand nach dem Wechsel abgesichert sind. Die unmittelbaren Folgeereignisse nach …Dc8 sowie die zwei verbleibenden Ereignisse nach …Kd8 müssen separat behandelt werden. Auch danach bleiben 34 späte schlagfreie Klassen, 256 frühe Erstschlagverläufe, weitere frühe schlagfreie erste Landungen und die massive Erweiterung des Landungs- und Schlagbudgets offen.
