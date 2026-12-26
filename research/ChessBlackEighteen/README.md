# R2.H2 · Der Wartezweig der letzten b7-Klasse und frühes Sxc6

**26. Dezember 2026 – weitere überprüfte Teilbeweise. R2.H2 bleibt offen.**

## Geltungsbereich

Wir behalten die lokale Strategie aus [ChessBlackTwelve](../ChessBlackTwelve) bei: Schwarz verhindert Matt bis einschließlich der sechsten weißen Landung mit Ziel auf den Reihen 5–8, sofern bis dahin höchstens vier solcher Landungen schlagen. Züge innerhalb der oberen Hälfte zählen ebenfalls. Unbeschränkt viele weiße Züge in die untere Hälfte sind zulässig; ein Matt davor darf nicht übergangen werden. Die Garantie wird weiterhin nur für die nachstehend geschlossenen Fallmengen beansprucht.

| Abdeckung unter dem gemeinsamen Aufbau | Forschung XVII | Forschung XVIII |
| --- | ---: | ---: |
| Späte Erstschlagklassen, beide Turmphasen | 25 / 26 | 25 / 26 |
| Späte schlagfreie Erstlandeklassen, beide Phasen | 24 / 58 | 24 / 58 |
| Frühe Erstschläge im fünften weißen Zug | 82.986 / 82.986 | 82.986 / 82.986 |
| Frühe Erstschlagverläufe W3–W5 | 84.764 / 85.020 | **84.773 / 85.020** |
| Speziell frühes Sxc6, W3/W4 | 41 / 53 | **50 / 53** |
| Folgeereignisse nach …Dc8 im verbliebenen späten Txb7-Zweig | 78 / 91 generisch | **88 / 91** (einschließlich geometrischer Ausschlüsse und Wartezweig) |

Die letzte Zeile ist eine lokale Frontier-Zählung **innerhalb** der letzten späten Erstschlagklasse, nicht eine Zählung weiterer Eröffnungsklassen. Die 99,70948 % der frühen Erstschlagverläufe sind kein Lösungsprozentsatz für R2.H2.

## 1. Vollständiger bedingter Wartezweig nach Txb7 …Tb8 Txb8+ …Dc8

Die Restklasse aus [ChessBlackSeventeen](../ChessBlackSeventeen#3-rest-des-letzten-späten-txb7-falls) erfordert unmittelbar nach Txb8+ die ursprüngliche Stapelung: weißer Bauer b2, zweite Schwerfigur b3, fesselnde Figur a4 (La4 oder Da4); b4 ist durch den ersten Turmschlag geräumt. Schwarz hat …Dc8 gespielt. **Wenn Weiß nun einen Zug in seiner eigenen Hälfte ausführt, ohne den Turm b8 zu bewegen, kann Schwarz …Kd8 antworten.**

Nach diesem einen nicht angerechneten weißen Zug und …Kd8 sind exakt die drei früher offenen typisierten Ereignisse Txc8, Dxc6, La5 zu schließen. Txc8 war in XVII abgesichert. Für Dxc6 und La5 werden jetzt sämtliche Ausgangsfelder der konkret bekannten Figuren und die möglichen Eintrittsquellen der Dame bzw. des Läufers enumeriert. Unbekannte Figuren dürfen die Wege nur weiter versperren. Der erste weiße Außenzug kann entweder alle drei beobachteten Figuren unangetastet lassen oder eine davon auf ein geometrisch mögliches Feld versetzen.

| Ereignis | Geometrische Teilfälle | Abgedeckt |
| --- | ---: | ---: |
| Dxc6 | 74 | 74 |
| La5 | 90 | 90 |
| Summe | 164 | **164** |

67 Teilfälle folgen aus älteren positiven Beobachtungszertifikaten, 55 aus 15 neuen zusammengefassten Tests; in 42 Teilfällen ist nach der schwarzen Antwort …Dxb8 der einzige generisch offene nächste Eintritt Txb8 geometrisch unmöglich (b4 ist nach La5 leer; auf b3 steht kein weißer Turm, und der Bauer b2 versperrt den Weg von b1). Die 42 Ausschlüsse verwenden die vollständige 74-Zeilen-Folgetabelle nach …Dxb8. Keine fehlende oder OPEN-Zeile wird als positiver Beweis gewertet.

Damit sind **alle 91 Folgeereignisse nach …Kd8 in diesem bedingten Wartezweig** abgedeckt. Beliebig viele weitere Außenzüge sind durch die jeweils zertifizierte generische oder beobachtete Rekursion berücksichtigt, nicht durch eine zusätzliche Begrenzung der gespielten Züge.

- Aufzählung: [prepare_wait.py](prepare_wait.py), [164 Ausgangsfälle](logs/WaitPartitions.json), [15 Gruppen](logs/WaitGrouped.json).
- Unabhängige Geometrie- und Legalitätsprüfung: [audit_wait.py](audit_wait.py), [Audit](logs/audit-wait.log).
- Suchzertifikate: `logs/WaitG*.log`, [Dxb8-Folgetabelle](logs/Qc8-Kd8-Ba5-Qxb8.log).
- Lean: [LowerSources.lean](lean/LowerSources.lean), insbesondere `b4_empty_after_Ba5`, `Rxb8_excluded`.

## 2. Unmittelbare Folgeereignisse nach …Dc8

Ohne den vorausgesetzten weißen Außenzug sind von den 91 generischen Ereignisarten 78 direkt PASS. Die neue genaue Zerlegung der zwölf übrigen unmittelbaren Ereignisse (zusätzlich zum Wartefall) enthält 69 geometrische Ausgangsfälle in 29 Gruppen. Acht der zwölf ehemals offenen Arten sind nun durch genaue Beobachtungen oder Ausschluss geschlossen: Db7, Sa6 (unmöglich, weil einziger unterer Quellplatz b4 leer ist), Da6, Se6, Sa5, La5, Sc5, Se5. **Sd5** ist zusätzlich geschlossen, auch in der Konstellation La4/Tb3/b2-Bauer: …Kd8 liefert den positiven beobachteten Test. Der unabhängige Audit prüft die Relevanz der älteren positiven Zertifikate, jede verwendete neue erste schwarze Antwort und die vollständige Quellfeldaufzählung. 53 von 69 unmittelbaren Quellpartitionen sind damit schon durch die erste Reaktionsstufe bewiesen.

Zusammen mit dem Wartezweig bleiben **drei** unmittelbare Ereignisarten offen:

- **Txc8:** Die Antwort …Lxc8 ist in den beiden Stapeltypen mit der Dame auf a4 oder b3 abgesichert. Bei La4/Tb3 muss die weiße Dame außerhalb der oberen Hälfte liegen. Alle 28 möglichen Damenfelder werden geprüft; 26 bestehen den Test. Offen bleiben Dg4/Dh3, von wo die Dame nach …Lxc8 auf c8 mattsetzen kann. Die alternative Antwort …Kd7 wurde untersucht: 12/23 gruppierte unmittelbare Teiltests und 29/32 gruppierte Wartefortsetzungen nach …Kxc8 sind positiv, aber das ist keine vollständige Strategie.
- **Lxc6:** Nach …Kd8: vollständige 87-Zeilen-Tabelle, davon 85 generisch PASS; die zwei verbleibenden Ereignisarten Sa5 und Sc5 werden in 14 genaue Quellpartitionen zerlegt (vier positiv). Weitere Teilbeweise sind nötig.
- **Dxc6:** Nach …Kd8: 81 Ereignisse. Generische Lücken beim Turmschlag c8, De8, Dxc7, Sa5, Sc5 und Wartefall. Der Wartefall ist durch die vorangegangenen Belege (unveränderte oder versetzte weiße Turmbeobachtung) und einen neuen Sa4/Tb3/b2-Beobachtungstest vollständig abgesichert. Im direkten Rest sind 19/46 genaue Quellpartitionen positiv; Txc8 und De8 vollständig, Dxc7, Sa5, Sc5 offen.

Die Alternativen …Ld7 und …Sd7 nach Lxc6/Dxc6 sind keine vollständige Verteidigung: sofern Txc8 legal gespielt werden kann, ist die resultierende Stellung Matt. Das wird mit python-chess an allen vier abstrakten Stellungsgerüsten geprüft. Für …Sd7 beweist [BlockMate.lean](lean/BlockMate.lean) sogar, dass jede kompatible Außenstellung matt ist. [StackMate.lean](lean/StackMate.lean) stärkt den alten Gegenbeleg zu …Sxb8: mit einer eingedrungenen weißen Schwerfigur b8 und der Fesselungsfigur a4 ist die gesamte entsprechende Brettfamilie matt, unabhängig von allen anderen weißen Außenfiguren. Das sind konditionale Mattbeweise gegen feste Antworten, keine erzwungenen Mattführungen aus der Grundstellung.

Belege: [direkte 91-Zeilen-Tabelle](logs/Direct-Qc8.log), [Quellpartitionen](logs/DirectPartitions.json), [Damenaufteilung](logs/DirectRxc8Q.json), [Sd5](logs/Nd5groupK.log), [Audit](logs/audit-direct.log), [Code](audit_direct.py). Die alternativen, **unvollständigen** Suchstrategien stehen in [experiments](experiments/README.md).

## 3. Frühe Erstschläge Sxc6

Der einzige Sxc6-Verlauf im dritten weißen Zug lautet:

`1.Sf3 Sc6 2.Sd4 d6 3.Sxc6 bxc6`.

Weiß hat anschließend 19 legale Züge, alle mit Ziel in seiner eigenen Bretthälfte. Neu wählt Schwarz nach d2–d4, h2–h4, e2–e3 oder e2–e4 zuerst …Sf6 statt …Le6. Falls Weiß in W5 nochmals nur in seine Bretthälfte zieht, folgt …Le6. In allen anderen W4-Fällen bleibt die alte Reihenfolge …Le6, …Sf6. Die beiden Reihenfolgen führen nach W5 ohne obere Landung zum exakt selben Brett, mit gleichen Rochaderechten, gleicher en-passant-Information und gleicher Zugpartei.

Die vier ausgewählten W4-Präfixe haben 11 W5-Landungsereignisse, in acht generischen Zuständen. Alle acht sind mit Restbudget 4/3 abgesichert. Nach den 92 möglichen W5-Außenzügen in diesen vier Präfixen werden durch die nachgewiesene Transposition sämtliche schon vorher bewiesenen W6-Fälle wiederverwendet (329 obere W6-Landungen und 2.208 W6-Außenzüge in den vier Präfixen). Der unabhängige Audit der gesamten W3-Strategie prüft 19 W4-Züge, 21 W5-Landungen, 383 W5-Außenzüge, 846 W6-Landungen und 8.218 W6-Außenzüge. Es bleibt **kein unbewiesener Verlauf** in dieser W3-Klasse.

Für den ursprünglichen W4-Sxc6-Aufbau ist außerdem die hochbudgetierte Wiederholung der generischen W5-Dh5-Gruppe positiv. Damit sind acht weitere Erstschlagverläufe vollständig abgesichert, also 49/52 W4-Verläufe. Die verbliebenen drei betreffen W5 h5 (Bauer), dieselbe genaue Beobachtungsstellung nach verschiedenen Eröffnungsreihenfolgen. Die erfolglosen Versuche mit zusätzlichen Bauernbeobachtungen und konkreten Brücken werden ausdrücklich nicht als Beweis gezählt.

**Zuwachs: neun vollständige frühe Erstschlagverläufe.** Insgesamt 50/53 Sxc6-Verläufe, kumulativ 84.773/85.020 frühe Erstschlagverläufe.

- [Aufzählung und Transposition](prepare_nc6_alt.py), [acht Eingaben](logs/Nc6AltInput.txt), [Audit](logs/audit-nc6-alt.log), [neues Dh5-Zertifikat](logs/Ori14.log).
- [Nc6Order.lean](lean/Nc6Order.lean) beweist die tatsächliche Legalität beider Entwicklungsreihenfolgen für **jede** kompatible weiße Außenstellung sowie die Erhaltung des oberen Bretts bei jedem legalen weißen Zug mit unterem Ziel und die identische Endaufstellung.

## 4. Formaler Status, Reproduktion und verbleibende Arbeit

Alle vier neuen Lean-Module wurden mit Lean 4.33.1 kernelgeprüft, ohne `sorry`, `native_decide` oder zusätzliche Axiome. Die ausgegebenen Axiomabhängigkeiten sind Teilmengen von `propext`, `Classical.choice`, `Quot.sound`. Sie verwenden die aus OMA abgeleiteten Standalone-Schachregeln; **sie beweisen nicht das vollständige OMA-Theorem R2.H2**. Die C++-Rekursion wird durch ausführbare wiederholbare Suchtests zertifiziert; der unabhängige Python-Audit überprüft die Fallaufzählung, die Anfangslegalität, Restbudgets und die Übergänge, nicht alle rekursiven C++-Knoten durch eine zweite Implementierung. Warnungen des Lean-Linters sind dokumentiert, keine Beweisannahmen.

Reproduktion aus diesem Forschungszweig mit den früheren ChessBlack*-Ordnern:

```bash
python -m pip install python-chess
python ChessBlackEighteen/audit_wait.py
python ChessBlackEighteen/audit_direct.py
python ChessBlackEighteen/audit_nc6_alt.py
bash ChessBlackEighteen/check-lean.sh
python ChessBlackEighteen/replay.py  # erneute positive C++-Tests, langsam
cd ChessBlackEighteen && sha256sum -c SHA256SUMS
```

Der vollständige Lean-Abhängigkeitslauf für die ersten drei Dateien und der zusätzliche Kernel-Lauf für BlockMate wurden ausgeführt; die drei unabhängigen Audits und die aufgeführten positiven C++-Tests wurden ausgeführt. Das zusammenfassende Replay-Skript ist für einen erneuten vollständigen Lauf vorgesehen (dieser zweite Gesamtlauf wurde in dieser Runde nicht nochmals durchgeführt).

Nächster konkreter Angriff: Txc8 mit Dg4/Dh3; die zwei verbliebenen Springerankünfte nach Lxc6 …Kd8 und die drei direkten Lücken nach Dxc6 …Kd8. Der gemeinsame Aufbau hat noch 247 nicht geschlossene frühe Erstschlagverläufe, 34 späte schlagfreie Klassen und die noch offene 26. späte Erstschlagklasse, zusätzlich frühe schlagfreie Erstlandungen. Selbst der vollständige lokale Vier-Schlag-/Sechs-Landungen-Satz wäre nicht R2.H2: Die [Originalhypothese](https://lefttosolve.com/p/wp-first-move-advantage-in-chess.R2.H2/agent.txt) verlangt eine schwarze Nichtverluststrategie über 11.800 tatsächliche Halbzüge **ohne** diese zusätzlichen Einschränkungen. Die Verallgemeinerung und die Einbettung in OMA.Game bleiben offen.
