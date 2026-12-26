# R2.H2 – statische Remisschwellen, neue Gegenbelege und alternative Abwehr

**19. Forschungsfortsetzung, 26. Dezember 2026. R2.H2 ist offen.**

## 1. Neue globale Charakterisierung (Lean)

Ziel ist die tatsächliche schwarze Nichtverluststrategie R2.H2, nicht nur eine bedingte Suche bis zur sechsten Landung. [R2.H2.R1](https://lefttosolve.com/p/wp-first-move-advantage-in-chess.R2.H2.R1) von @winsid96 verwendet einen ganzzahligen Schwellenwert pro Stellung **und Resttiefe**. Der vorliegende Satz eliminiert die Resttiefe vollständig. Sei (p) eine rohe Stellung einschließlich Zugpartei, Rochaderechte und en-passant-Feld, und (c) der Halbzugzähler.

* `SafeN n p c` ist die geschichtsfreie Sicherheit bis Tiefe n, mit Mattprüfung auch bei c=100.
* `Safe p c := ∀ n, SafeN n p c` ist die Sicherheit für jede Tiefe.
* `exact_labels`: Eine Funktion T : Position → Nat mit 0 ≤ T ≤ 101 charakterisiert Safe durch T(p) ≤ c (für c ≤ 100).
* `sufficient`: Ein einziges lokales Schwellenzertifikat mit T(Start)=0 genügt für **H2**. Diese Richtung braucht weder einen Spiellängenbeweis noch R2.H3.
* `exact_H2`: Umgekehrt folgt aus H2 ein solches statisches Zertifikat, mithilfe der upstream bereits bewiesenen Schwesterhypothese [R2.H3](https://lefttosolve.com/p/wp-first-move-advantage-in-chess.R2.H3) und des geschichtsfreien Arguments von R1. H3 bleibt in der Standalone-Datei ein expliziter Parameter (kein Axiom und kein `sorry`).

### Eindeutigkeit und explizite Rückwärtsgleichung

Die neue Datei [Bellman.lean](lean/Bellman.lean) beweist `unique_bellman` und `bellman_H2`. Ein solcher exakter Schwellenwert T ist die **eindeutige** Lösung der folgenden Gleichungen im Wertebereich 0..101:

* Ist Schwarz matt, beträgt T(p)=101.
* Ist Schwarz nicht matt und existiert kein legaler Zug, beträgt T(p)=0.
* Andernfalls setze für jeden legalen Zug m mit Folgestellung q die Kosten
  * Bauern- oder Schlagzug: 0, wenn T(q)=0; sonst 100.
  * Ruhiger Zug: max(0,T(q)−1).
  Auf Schwarz am Zug wird das Minimum, auf Weiß am Zug das Maximum dieser Kosten genommen.

Genauigkeit bei 100: Das geschichtsfreie Modell hält bei c=100 unter der Voraussetzung, dass Schwarz nicht matt ist. Zu einem weißen Zug bei c=100 gelangt die tatsächlich gewählte schwarze Strategie gar nicht: Schwarz beansprucht vorher das Remis durch den beabsichtigten legalen Zug. Der Schwellenwert darf daher nicht als Aussage über eine beliebige, isolierte FEN mit Weiß am Zug und Halbzugzähler 100 missverstanden werden.

Beweis der Eindeutigkeit: Das Brettgewicht B aus R1 fällt bei jedem Bauern- oder Schlagzug streng und steigt sonst nie. Für c<100 fällt der Rang 101 B(p)+100−c bei jeder legalen Kante streng. Induktion über diesen Rang zeigt, dass zwei Lösungen bei jeder Abfrage T(p) ≤ c übereinstimmen müssen; der Wertebereich bestimmt damit T(p) eindeutig. Insbesondere

**R2.H2 genau dann, wenn T(initial.pos)=0** (unter der eingangs genannten, bereits bewiesenen H3).

Diese Charakterisierung spart die Resttiefe und die Historie, aber nicht die astronomische Anzahl der Stellungen. Die Berechnung oder ein struktureller Beweis von T(initial.pos)=0 fehlt. Sie ist keine Lösung des Spiels.

Formale Quellen: [StaticThreshold](lean/StaticThreshold.lean), [Irreversible](lean/Irreversible.lean), [ForgetHistory](lean/ForgetHistory.lean), [StaticEquivalence](lean/StaticEquivalence.lean), [Bellman](lean/Bellman.lean). Alle wurden mit Lean 4.33.1 kernelgeprüft, mit ausschließlich propext, Classical.choice, Quot.sound als Axiomabhängigkeiten. Die Schachregeln sind die dokumentierte Standalone-Portierung aus ChessBlackFourteen. [Prüfprotokoll](logs/lean-verification.log).

[Einzelnes Schwellenzertifikat](reduction/R2.H2.static.lean) und [vorgeschlagene OMA-Reduktion R2.H2.R2](reduction/wp-first-move-advantage-in-chess.R2.H2.R2.lean) verwenden die echten Modulnamen und die unveränderte H2. Die zweite Datei hat zwei unabhängige Hypothesen: alle ersten weißen Bauernzüge bzw. alle übrigen legalen ersten Züge. Sie wurde mit identisch benanntem Standalone-Regelmodul und der wörtlichen H2 geprüft ([Protokoll](logs/proposed-split.log)); die offizielle Mathlib-CI ist noch ausstehend. Die beiden Hypothesen werden nicht behauptet. Ein separater Einreichungszweig enthält genau diese Reduktionsdatei.

## 2. Korrektur eines bisherigen Suchschritts

Die frühere beobachtete Rekursion (Watch) prüfte an der letzten Landung nur Zielfelder in der Angriffsgeometrie des schwarzen Königs. Das ist bei bekannten Außenfiguren als Strahlenblockern nicht generell zulässig.

Konkrete legale Stellung: `2rkr3/2p1p3/8/8/3N4/3R4/8/K7 w - - 0 1`. Weiß spielt Sf5# von d4: nicht das Zielfeld f5, sondern die durch d4 freigegebene Turmlinie d3–d8 setzt matt. [Discovered.lean](lean/Discovered.lean) beweist sowohl Legalität und Matt als auch die fehlende Zielfeld-Angriffsgeometrie. [Regressionstest](logs/last-target-regression.log).

`watch19.hpp` entfernt diese Beschneidung bei einem möglichen beobachteten Strahlenblocker, und **alle neuen positiven Watch-Tests laufen mit NO_LAST_PRUNE** (keine Beschneidung an dieser Stelle). Zusätzlich kann die terminale Materialüberdeckung mit INJECTIVE_COVER eine injektive Angreiferbelegung prüfen. Jedes Rechenlimit gilt nur als Nichtnachweis, nie als Erfolg. Mehrere frühere positive Zeilen wurden mit korrigierter Suche reproduziert, die vollständige Rückprüfung wurde nicht beendet. Die früheren, von der Beobachtungsrekursion abhängigen Abdeckungszahlen (u.a. 84.773 / 85.020 und 25 / 26) sind daher **historische, vorläufige Zählungen**, keine jetzt vollständig revalidierten Beweise. Der Gegenbeleg an sich widerlegt nicht jene globalen Teilaussagen.

## 3. Acht konkrete Gegenbeispiele gegen eine feste späte Antwort ...Dc8

Die bisherige Strategie nach Txb7, ...Tb8, Txb8+ wählte in schwierigen Stapelstellungen ...Dc8. Ein legaler Gegenzug in einer abstrakten Stellung genügt nicht, um diese Wahl zu widerlegen; erforderlich ist ein tatsächlich erreichbarer Verlauf samt vollständigem weißem Mattbaum.

Mit festem Samen 1906 erzeugt [stack_samples.py](experiments/stack_samples.py) aus der Grundstellung mit der bisherigen schwarzen Aufbau- und Pendelstrategie 2.000 variierte weiße Unterhälftenverläufe. Von 3.897 distinkten gültigen Diagnosestellungen (93 mit zwei und 3.804 mit drei verbleibenden oberen Landungen) findet der endliche Mattprüfer sieben vollständige Mattbäume nach dem dritten Schlag Txc8. Eine gezielte Verkürzung liefert ein achtes, nur 47 Halbzüge langes Präfix.

[Sieben Mattbäume](logs/ForcedMateTrees.json), [kurzer Mattbaum](logs/ShortMate.json), [unabhängiger Audit](audit_mates.py). Für alle acht Bäume werden **sämtliche** legalen schwarzen Antworten, die weißen Züge, die Nichtverfügbarkeit einer schwarzen Remisforderung und die Landungs-/Schlagbudgets mit python-chess geprüft. Alle Blätter sind Schwarz matt, bis spätestens zur sechsten oberen Landung und bei höchstens vier oberen Schlägen. Im kurzen Beispiel:

* Stellung nach weißem Txc8: `2R1kb1r/p1p1pppp/2npbn2/8/B1PPPN1P/NR5Q/PP1B1PP1/4K3 b k - 0 24`.
* Nach ...Lxc8 folgt Dxc8#.
* Nach ...Kd7 folgt Dxe6+ fxe6 Tb8; auf jede der 15 legalen schwarzen Antworten folgt Td8#.

Dies widerlegt die **feste Wahl ...Dc8** in diesen konkreten erreichbaren Stellungen, nicht die Gesamtstrategie mit einer anderen Antwort auf Txb8+ und nicht R2.H2.

## 4. Alternative ...Sd8 nach Txb8+

Für die acht Vorgängerstellungen stellt [charged_exact.cpp](search/charged_exact.cpp) unabhängig von den Remisansprüchen eine vollständige endliche Suche auf (noch 4 obere Landungen, höchstens 2 davon Schlagzüge, zusätzlich W weiße Außenzüge). W=0 und W=1: **alle acht SAFE mit ...Sd8**, ohne Cutoffs. Bei W=2: drei SAFE, fünf UNKNOWN wegen Rechenlimit. Ein unabhängiger [Python-Algorithmus](experiments/charged_python.py) bestätigt die acht W=0-Fälle. Das ist kein Beweis bei unbegrenzt vielen Außenzügen, und keine Aussage über alle kompatiblen Unterhälften.

Für den abstrakten Brettkern nach ...Sd8 enumeriert der korrigierte C++-Prüfer 99 typisierte weiße Fortsetzungsereignisse, einschließlich eines unbeschränkten Wartefalls. 83 sind generisch PASS. Unter den exakten Beobachtungen La4, Tb3, Bauer b2, Dame g4 oder h3 und keinem weiteren N/B/R/Q auf b4 werden 13 der 16 übrigen Ereignisarten für **beide** Damenfelder geometrisch ausgeschlossen oder durch genau beobachtete Antworten vollständig zertifiziert. Insbesondere Sc5 ist für sämtliche möglichen Quellfelder bestanden. Resultat **96/99**, verbleibend: La5, Sd5 sowie der Wartefall. Das gilt nur für diese bedingte Familie; die gesamte b7-Klasse bleibt offen. Der [Audit](audit_nd8.py) enumeriert Quellen unabhängig, überprüft die Restbudgets und die positiven ersten schwarzen Antworten unter allen möglichen einzelnen Außenangreifern (2.094 Prüfungen in der dokumentierten Fassung). Die vollständige rekursive C++-Invariante wurde nicht ein zweites Mal formal in Lean bewiesen.

## 5. Reproduktion

Vom gemeinsamen Forschungsordner mit den früheren ChessBlack*-Ordnern. Die Suchtests setzen C++17 und python-chess voraus; die Lean-Dateien benutzen Std statt Mathlib.

```bash
python -m pip install python-chess
bash ChessBlackNineteen/check-lean.sh
python ChessBlackNineteen/audit_mates.py
python ChessBlackNineteen/audit_nd8.py
python ChessBlackNineteen/experiments/charged_python.py 0
bash ChessBlackNineteen/replay-new.sh
cd ChessBlackNineteen && sha256sum -c SHA256SUMS
```

Der [Replay](replay-new.sh) umfasst die wichtigsten neuen Suchtests. Lange, abgebrochene und unvollständige Diagnosen unter logs/nd8 und logs/replay sind bewusst als solche erhalten. Ein OPEN oder eine leere Zeile bedeutet nie einen weißen Gewinn oder ein gültiges Zertifikat. Stand des Ansatzes: Anstelle weiterer ungezielter Vollsuchen sollte ein strukturelles statisches Schwellenzertifikat für eine invariantenbasierte, geschlossene Menge von Stellungen konstruiert werden. Lokal ist nach ...Sd8 insbesondere der unbeschränkte Wartezweig kritisch.
