# R2.H2 – die gesamte späte Dxb7-Klasse ist geschlossen

**Forschung von @ipt01titus, 26. Dezember 2026.** Fortsetzung von [ChessBlackFourteen](../ChessBlackFourteen). Der letzte offene Damenrückzug ist durch eine neue schwarze Pendelinvariante abgeschlossen. Auch der entsprechende Turmrückzug ist damit abgesichert.

| Späte Erstschlagklassen | Vorher | Jetzt |
| --- | ---: | ---: |
| Vollständig computergestützt bewiesen | 24 | **25** |
| Offen | 2 | **1** |
| Insgesamt | 26 | 26 |

**Genaue Aussage.** Als Landung zählt jeder weiße Zug mit Ziel auf den Reihen 5–8, unabhängig vom Ausgangsfeld. Schwarz verhindert Matt bis einschließlich der sechsten weißen Landung, falls höchstens vier der sechs Landungen schlagen und die **erste Landung** ein später Dxb7-Schlag ist (ab dem sechsten weißen Zug). Vor der ersten Landung spielt Schwarz …Sc6, …d6, …Le6, …Sf6, …Dd7 und pendelt anschließend zwischen Ta8 und Tc8. Die Aussage gilt für beide ursprünglichen Turmphasen sowie beliebig viele eingeschobene weiße Außenzüge. Es ist keine Aussage über eine beliebige Stellung mit einer Dame auf b7. Die erste Landung darf insbesondere nicht durch eine frühere schlagfreie Landung ersetzt werden.

Das ist eine Teiluntersuchung zu [R2.H2](https://lefttosolve.com/p/wp-first-move-advantage-in-chess.R2.H2), dessen eigentliche Aussage 11.800 tatsächliche Halbzüge betrifft. Die vollständige Sechs-Landungen-/Vier-Schlag-Aussage aus der Grundstellung und das H2-Ziel selbst bleiben offen.

## 1. Neue Antwort auf jeden Rückzug

Nach dem ersten Dxb7 antwortet Schwarz in beiden alten Turmphasen …Tb8. Alle anderen weißen zweiten Ereignisse wurden in den [früheren Untersuchungen](../ChessBlackFourteen/README.md#4-der-gesamte-unmittelbare-dxb8-zweig) abgesichert. Der letzte offene Fall war ein Rückzug der Dame in die Reihen 1–4. Dieser kostet keine zusätzliche Landung und keinen zusätzlichen Schlag. Es bleiben daher **fünf Landungen und drei Schlaglandungen**.

Die neue Strategie schlägt die zurückgezogene Dame nicht. Schwarz spielt

> …Tb8–b6; bei jedem weiteren weißen Außenzug …Tb6–b7 bzw. …Tb7–b6.

Vor der ersten Landung gab es weder eine weiße Umwandlung noch einen weiteren Schlag. Deshalb besitzen die weißen Außenfiguren nach dem Rückzug den vollen ursprünglichen Materialvorrat. Es steht keine weiße Figur in der schwarzen Hälfte. Alle 15 noch vorhandenen schwarzen Figuren befinden sich dort; nur der Bauer b7 fehlt. Die beiden lokalen Aufstellungen sind:

- **A, Tb6:** `4kb1r/p1pqpppp/1rnpbn2/8/8/8/8/8`
- **B, Tb7:** `4kb1r/prpqpppp/2npbn2/8/8/8/8/8`

Die FEN-Teile zeigen nur den schwarzen Kern. Die weißen Reihen 1–4 sind ausdrücklich nicht als leer anzunehmen! Jede zulässige Position der weißen Figuren dort wird überapproximiert.

Der erste Zug Tb8–b6 ist legal, weil b7 und b6 frei sind und der schwarze König e8 unabhängig von allen weißen Außenfiguren sicher bleibt. Dasselbe gilt für die beiden reversiblen Pendelzüge. Die Strategie hängt **nicht** vom konkreten Rückzugsfeld ab. Damit ist sogar die größere Abstraktion mit beliebigen weißen Außenstellungen abgeschlossen, nicht nur der nachgewiesene geometrische Rückzugsbereich.

## 2. Vollständige Ereignistabellen und konkreter Antwortzug

In beiden Wartephasen ist jede weiße Landung in der oberen Hälfte eine neue Ankunft. Eine solche Ankunft verbraucht eine Landung und ggf. einen Schlag. Ein weißer Außenzug ist dagegen durch den Übergang in die andere Pendelphase abgesichert, ohne das Restbudget herabzusetzen.

| Weißer nächster Zug | Phase A, Tb6 | Phase B, Tb7 |
| --- | ---: | ---: |
| Bauernlandung | 8 | 8 |
| Springerlandung | 16 | 16 |
| Läuferlandung | 17 | 18 |
| Turmlandung | 19 | 20 |
| Damenlandung | 19 | 20 |
| Königslandung | 1 | 1 |
| **Summe unterschiedlicher Landungs-/Typereignisse** | **80** | **83** |
| Darunter Schläge | 27 | 26 |
| Im rekursiven Test geschlossen | **80** | **83** |
| Offen | **0** | **0** |

[departure.cpp](search/departure.cpp) erzeugt zunächst unabhängig vom zurückgezogenen Typ die exakt gleiche Kernstellung. Es prüft sämtliche Ereignisse in beiden Phasen. Anders als bei den vorherigen booleschen Diagnosen wird in jeder erfolgreichen Zeile die erste konkrete schwarze Antwort ausgegeben. `reply f t u` bedeutet einen schwarzen Zug vom Feldindex f nach t; u ist −1 oder vorübergehend aus der Kernmenge ausgeschlossenes Feld des neu angekommenen weißen Steins. Feldindizes: a8=0, b8=1, …, h1=63.

Die vorliegenden **vier vollständigen Läufe** benutzen ein pro Ereignis erneuertes Suchbudget von 40 Millionen Cache-/Suchaufrufen. Es trat in keinem der vier Läufe ein Cutoff auf. Die Standardvariante `MANY_INTRUDERS` aus ChessBlackFourteen und die zusätzlich freigeschaltete `ALL_N`-Variante erzeugten exakt dieselben 163 Antwortzeilen (abgesehen von Zeitangaben):

- [Tb6, bisheriger Solver](logs/departMany-17.log) · [erweiterter Solver](logs/departAll-17.log)
- [Tb7, bisheriger Solver](logs/departMany-9.log) · [erweiterter Solver](logs/departAll-9.log)

**Die Erweiterung ALL_N ist somit für das Ergebnis nicht notwendig.** Insbesondere werden keine nur durch die zusätzliche Makro-Option bewiesenen Fälle beansprucht.

Die [unabhängige Prüfung mittels python-chess](audit.py) erzeugt für jeden weißen Typ alle geometrisch möglichen Außenausgangsfelder und legal möglichen oberen Ziele (unter Weglassen unbekannter äußerer Blockierer). Sie bestätigt die exakte Übereinstimmung der Ereignismengen und Schlagbudgets mit den beiden Tabellen. Sie rekonstruiert jeden 163 Antwortzug und prüft dessen Legalität gegen alle zulässigen einzelnen Außenangriffe. Weitere Außenfiguren können die Angriffslinien nur zusätzlich blockieren. Einschließlich der Aufbau- und Pendelzüge enthält der [Audit](logs/audit.log) 121.776 einzelne Angriffsprüfungen. Auch die [frühere b7-Fallabdeckung](logs/prior-b7-audit.log) einschließlich des Dxb8+-Zweigs ist erneut unabhängig geprüft.

### Warum das ein Schutz bis einschließlich Landung sechs ist

Für jede neue Ankunft gibt der rekursive Solver eine tatsächliche sichere schwarze Antwort und eine Fortsetzung mit vier verbleibenden Landungen aus, davon zwei oder drei Schlägen. Er verwendet die unveränderten lokalen Beweisregeln aus [ChessBlackFourteen](../ChessBlackFourteen/search/extended/wide3.hpp):

1. Eine akzeptierte schwarze Antwort ist ein geometrisch legaler Zug mit sicherem schwarzen König, für alle in der Abstraktion möglichen weißen Außenstellungen. `keep` akzeptiert ausschließlich sichere Aufstellungen mit einer vollständig abgeschlossenen Folgeinvariante.
2. `phase` prüft alle internen Landungen, neuen Ankünfte und möglichen Wegzüge der registrierten weißen Figuren. Auf jeder Landung sinkt das Landungsbudget; ein Schlag ist auch auf der letzten Landung anzurechnen. Ein Wegzug ist ohne Abzug zu behandeln.
3. `hold` deckt beliebig viele Züge ab, die den weißen Kern nicht verändern: durch einen Gegenschlag, einen legalen reversiblen Zustandspaarwechsel oder – bei kleinem Budget – einen monoton fortschreitenden Bauernzug mit bereits zertifizierter Fortsetzung.
4. Eine Figur auf einem ausgeschlossenen Kernfeld wird dem Außenbestand zurückgegeben. Dies verstärkt die zu prüfende Aussage: Züge zu solchen ausgeschlossenen Feldern werden nicht zur Reduktion des verbleibenden Budgets benutzt. Eine frühere Umwandlung führt zur materialunabhängigen Überapproximation, nicht zu einem falschen Vorrat der ursprünglichen Figuren. Alle Suchabbrüche liefern false, niemals eine positive Behauptung.
5. Der letzte zulässige weiße Zug wird durch `lives` geprüft. Es genügt, dass Schwarz nicht im Schach ist oder mindestens eine legale Antwort besitzt. Dies schließt Matt auch **auf** der letzten Landung aus.

Die neuen zwei vollständigen Tabellen bilden eine geschlossene Warteinvariante: Jede nicht angerechnete weiße Aktion kann die Außenbesetzung ändern, aber keine obere Figur entfernen oder erzeugen. Danach ist die andere Phase sicher erreichbar. Jede angerechnete Aktion geht dagegen in eine bereits abgeschlossene rekursive Restverteidigung über. Folglich bedarf es keiner Annahme über eine maximale Anzahl weißer Außenzüge. Endet die Partie vorher regelgemäß remis oder mit einem schwarzen Gewinn, ist kein weiteres Verteidigungsmanöver erforderlich.

## 3. Lean: der tatsächliche Rückzug und die unbegrenzte Warteinvariante

[**B7Retreat.lean**](lean/B7Retreat.lean) verwendet die eigenständige Schachregeldefinition [Rules.lean](../ChessBlackFourteen/lean/Rules.lean) und deren bewiesene Entscheidungsverfahren [Decisions.lean](../ChessBlackFourteen/lean/Decisions.lean). Es formalisiert die beiden tatsächlichen Bretter und prüft unter anderem:

- `exterior_never_checks` und `king_protected`: kein Außenangreifer kann in einer der drei Kernaufstellungen (Tb8, Tb6 oder Tb7) den schwarzen König e8 angreifen.
- `rook_reply`: jeder der drei angegebenen schwarzen Turmzüge ist in **jeder** kompatiblen tatsächlichen Außenstellung legal und führt in genau die nächste Kernaufstellung.
- `white_lower_preserves`: jeder legale weiße Zug mit Ziel in den Reihen 1–4 bewahrt die Kernstellung, ausdrücklich auch Rochade und en passant.
- `wait_round`: nach jedem solchen Außenzug ist Schwarz nicht matt und der vorgeschriebene tatsächliche schwarze Antwortzug legal; dieselbe Invariante gilt im nächsten weißen Zug.
- `retreat_board` und `retreat_reply`: ein legaler Rückzug der Dame **oder** des Turms von b7 in die untere Hälfte geht unmittelbar in das gemeinsame Pendelmanöver über.
- `queen_only_b_file`, `retreat_above_pawn`, `retreat_destinations`: Geometrie und Blockierung der b-Linie; siehe unten.
- `only_stacked_rooks`: notwendige exakte Positionen für die unmittelbar aufeinanderfolgenden b-Linien-Angriffe der beiden weißen Türme.

Alle Sätze wurden mit Lean 4.33.1 geprüft, ohne `sorry`, ohne `native_decide`, ohne zusätzliche Axiome. [Prüfprotokoll](logs/lean.log). Die formale Verknüpfung des gesamten rekursiven C++-Solvers mit OMA.Game ist weiterhin offen. Die rekursiven PASS-Ergebnisse sind daher ein **extern computergestützter** Teilbeweis, nicht ein in Lean vollständig verifiziertes Schachtheorem.

## 4. Zusätzliche Eingrenzung der einzigen offenen Erstschlagklasse

Vor der ersten späten Landung kann kein weißer Bauer die Linie wechseln: Schwarz hat stets sämtliche Figuren in der oberen Hälfte, und Weiß hat noch keinen Zug in diese Hälfte ausgeführt. Es war also kein weißer Schlag möglich (auch en passant auf einem unteren Zielfeld ist bei dieser schwarzen Aufbaufolge unmöglich). Der weiße b-Bauer steht weiterhin auf b2, b3 oder b4.

Die Dame kann b7 nach unten nur entlang der b-Linie verlassen; die Diagonale in Richtung c6 ist vom schwarzen Springer blockiert. Ein Rückzug auf oder unter den eigenen b-Bauern ist ausgeschlossen. Damit sind tatsächlich nur die drei Paarungen

| b-Bauer | Damenrückzug |
| --- | --- |
| b2 | b3 |
| b2 | b4 |
| b3 | b4 |

möglich. Der neue Beweis braucht diese Einschränkung nicht einmal.

Die gleiche Beobachtung verengt die letzte verbleibende Klasse **Txb7**. Auch hier ist die ursprüngliche Figur von b3 oder b4 gekommen. Der weiße zweite Turm und der b-Bauer sind während Txb7, …Tb8, Dxc6 bzw. Txb8+ noch unverändert auf ihren ursprünglichen Außenfeldern. Soll der verbleibende Turm sofort erneut auf b7 oder b8 angreifen können, müssen beide Türme oberhalb des b-Bauern auf derselben Linie stehen, der erste Turm weiter oben. Das einzige mögliche Tripel ist:

**b2: Bauer, b3: zweiter Turm, b4: erster Turm.**

Lean beweist die notwendigen geometrischen Bedingungen in `only_stacked_rooks`; der Audit bestätigt die einzige mögliche Belegung. Das heißt insbesondere: Die vier bisher offenen b-Linien-Felder des zweiten Turms im Dxc6-Restzweig schrumpfen für tatsächlich erreichbare Präfixe auf **b3**. Die weitere Folge mit Lg4 oder Lh3 ist weiterhin offen.

Der ursprüngliche [Txb7-Rest](../ChessBlackFourteen/README.md#5-weitere-fortschritte-nach-txb7) hat nur noch zwei Arten offener zweiter Ereignisse:

- direktes Txb8+ (die feste Rücknahme …Sxb8 ist nachweislich nicht immer ausreichend);
- die Dxc6-Folge im beschriebenen einzigen tatsächlich erreichbaren Doppel-Turm-Aufbau, zuletzt mit den beiden Läuferfeldern g4/h3.

Der Turmrückzug selbst ist vollständig erledigt. Das frühere echte Mattbeispiel bleibt gültig und erfüllt genau die notwendige b2/b3/b4-Konfiguration; daraus folgt kein Gegenbeweis gegen eine andere, adaptive Verteidigung.

## 5. Reproduktion

Vom gemeinsamen Forschungsordner aus:

```bash
python -m pip install python-chess
python ChessBlackFifteen/replay.py --both
bash ChessBlackFifteen/check-lean.sh
cd ChessBlackFifteen && sha256sum -c SHA256SUMS
```

Der Replay benötigt die früheren Forschungsordner und g++ mit C++17. Die beiden vollständigen Varianten wurden jeweils separat kompiliert und ausgeführt; die Zeiten in den Ausgaben sind CPU-Zeiten. Das Audit ist bewusst kein zweiter unabhängiger vollständiger Rekursionstest. Die früheren Eröffnungspfadzahlen (80.273/85.020 und 78.707/82.986 im fünften Zug) wurden in diesem Schritt nicht erweitert. Lediglich die späten Erstschlagklassen ändern sich von 24 auf 25.

[Experimente](experiments/README.md) dokumentiert ergänzend die verworfenen Tauschansätze und die ursprünglichen konservativen Cutoffs.
