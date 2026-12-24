# R2.H2, zwei Grenzübertritte und die fünfte Landung

**Schwarz kann Matt bis einschließlich der fünften weißen Landung verhindern, wenn höchstens drei der ersten vier Landungen Schlagzüge sind.** Die fünfte selbst darf schlagen. Die gemeinsame Verteidigung deckt überdies die meisten Fälle mit vier Schlägen ab. Für den verbleibenden Fall müssen die ersten drei Landungen Schläge auf e6 sein. Der zweite davon muss ein Springerschlag sein. Die genauen Ausnahmen stehen unten.

Eine weitere Verteidigung übersteht den **zweiten weißen Grenzübertritt** einschließlich aller Züge bis dorthin. Die Zahl der weißen Züge innerhalb der schwarzen Hälfte ist dabei nicht beschränkt. Für den vollständigen Beweis von [R2.H2](https://lefttosolve.com/p/wp-first-move-advantage-in-chess.R2.H2) genügen nach einer neuen Lean-Äquivalenz 2.953 Grenzübertritte. R2.H2 und der Spielwert von Schach bleiben offen.

| Begriff | Welche weißen Züge zählen? | Was wurde geprüft? |
|---|---|---|
| Landung | Jeder Zug mit Ziel auf den Reihen 5 bis 8 | Durch die fünfte mit den unten aufgeführten Ausnahmen. Der vierte Zug dieser Art ist in jedem Fall abgesichert. |
| Grenzübertritt | Nur ein Zug von den Reihen 1 bis 4 auf die Reihen 5 bis 8 | Durch den zweiten ohne Zusatzbedingung. Die erste eingedrungene Figur kann beliebig oft weiterziehen. |

Schwarz muss bei beiden Aufgaben bis zum jeweiligen Grenzzug durchhalten. Wird dieser nie gespielt, gilt die Garantie bis zum Partieende. Die beiden Verteidigungen haben unterschiedliche Anfangszüge. Die konkreten Schachrechnungen sind externe computergestützte Beweise. Lean prüft die Reduktionen, die allgemeine Schlussregel und den ersten Grenzübertritt. Eine formale Verifikation der C++-Suche gegen die Lean-Regeln steht aus.

## Welche vier Schläge noch fehlen

Bis zur ersten Landung spielt Schwarz Sc6, d6, Le6, Sf6 und Dd7, danach pendelt der Turm zwischen a8 und c8. Sobald Weiß landet, darf Schwarz die Antwort der beobachteten Stellung anpassen. Im gesamten Nachweis ist keine Vorhersage späterer weißer Züge erforderlich.

Die Tabelle gibt **notwendige Bedingungen für eine noch offene Fortsetzung** an. Alle Einträge einer Zeile müssen gleichzeitig zutreffen. Es handelt sich um die erste bis vierte Landung, mit beliebigen legalen Zwischenzügen. Die Angabe „Schlag“ erlaubt jede geometrisch mögliche weiße Figur.

| Zeitpunkt der ersten Landung und schwarze Turmstellung | Erste | Zweite | Dritte | Vierte |
|---|---|---|---|---|
| Weißer Zug 4 oder 5, oder später mit Ta8 | Txe6 | Sxe6 | Schlag auf e6 | Schlag auf e6 |
| Ab weißem Zug 6 mit Tc8 | Txe6 | Sxe6 | Schlag auf e6 | Schlag auf f6 |
| Ab weißem Zug 6 mit Tc8 | Sxe6 | Sxe6 | Dxe6 oder Txe6 | Schlag auf d6 oder f6 |

Im ersten Fall antwortet Schwarz auf Txe6 mit fxe6. In den späten Fällen ist fxe6 ebenfalls Teil des verfeinerten Nachweises. Die Tabelle belegt weder die Erreichbarkeit aller Muster noch ein erzwungenes Matt. Um die fünfte Landung vollständig zu sichern, würde es genügen, für alle noch offenen Stellungen unmittelbar nach Landung vier unter derselben bisherigen Verteidigung eine sichere Fortsetzung durch Landung fünf anzugeben.

### Drei konkrete Partien

[Die drei PGN-Beispiele](examples/e6.pgn) enthalten je ein legales Beispiel für die Muster der drei Zeilen. Sie zeigen, dass diese Schlagfolgen mit dem gewählten Aufbau möglich sind. Die schwarzen Züge nach dem ersten Schlag wurden für die Beispiele gewählt. Es ist nicht gezeigt, dass eine bestimmte Verteidigung diese Stellungen zulassen muss.

[python-chess](examples/check.py) prüft sämtliche Partiezüge und alle 2.431 Paare aus schwarzer Antwort und folgendem weißen Zug nach dem vierten Schlag. Keiner dieser Züge setzt sofort matt. Der [zusätzliche Schachtest](examples/tail.cpp) prüft für jeweils einen konkreten schwarzen Zug auch alle Zwischenzüge bis einschließlich zur fünften Landung. Im ersten Beispiel reicht 14…Se7 von c6 aus. In den beiden anderen genügt 17…gxf6. Der Test übergibt die Stellung direkt oder spätestens nach einer weiteren weißen Antwort und der nötigen Abwehr an einen lokalen Nachweis für eine letzte Landung. Diese drei [bestandenen Tests](logs/examples.log) lassen die übrigen Stellungen mit gleichem Schlagmuster offen.

### Abdeckung der Fälle

* Bis einschließlich zum fünften weißen Zug gibt es unter dem gemeinsamen Aufbau 983.923 Zugfolgen bis zur ersten Landung. 983.802 davon sind ohne Einschränkung der Schlagzahl abgedeckt. Bei 121 ersten Turmschlägen auf e6, davon zwei im vierten Zug und 119 im fünften, gilt die erste Tabellenzeile. [Frühe erste Eintritte](early/EARLY.md) und [weitere frühe Schläge](early/CAPTURES.md) dokumentieren die Aufteilung. Die Fälle im zweiten Zug und die Bauern sind bereits in [ChessBlackFive](../ChessBlackFive) behandelt.
* Für eine erste Landung ab dem sechsten weißen Zug gibt es in jeder der beiden Turmstellungen 84 geometrische Paare aus Figur und Ziel. Von den 168 Kombinationen sind 165 ohne jede Schlagbedingung abgedeckt. Die drei übrigen sind in der Tabelle enthalten. [Die Materialprüfung](late/RESERVES.md) ergänzt die früher geprüften 53 schlagfreien Paare pro Turmstellung. Die Paarzahlen gewichten weder Erreichbarkeit noch Häufigkeit.
* [E6Cut.lean](lean/E6Cut.lean) fasst die Tabelle zu einer etwas größeren Ausnahmemenge zusammen. Der Marker `track` bleibt bei Zügen außerhalb unverändert. `addHit` zählt Schläge unabhängig davon. `BlackE6.three` zeigt, dass jede so abgesicherte Verteidigung die Bedingung für drei Schläge erfüllt. `BlackE6.exact_remainder` zeigt die Äquivalenz der uneingeschränkten fünften Stufe zum gemeinsamen Präfix mit Schutz auch an den noch markierten Enden. Es wird keine Existenz eines solchen vollständigen Präfixes vorausgesetzt oder aus den Tests als Lean-Axiom übernommen.

### Warum die Tabelle stärker ist als drei Schläge

Die normalen Läufe in [early](early) und [late](late) bewahren die Garantie, solange höchstens drei der vier Landungen schlagen. Der [Zusatzlauf für e6](logs/e6.log) ersetzt ihre Antwort für die fraglichen ersten Schläge. [e6.cpp](late/e6.cpp) legt vor dem ersten Zugriff auf den Speicher das vierte Schlagziel und den ersten Figurentyp für genau einen Fall fest. [captures.cpp](early/captures.cpp) prüft in der Übersetzung mit `NARROW_E6` die vollständigen frühen e6-Gruppen unter der verschärften Bedingung erneut.

Der Parameter `need` erlaubt einen vorzeitigen Abschluss nach der vierten Landung nur dann, wenn noch alle geprüften Merkmale erfüllt sind. Bei der Übergabe nach dem zweiten weißen Eintritt wird auch dessen Typ und Ziel geprüft. In [reserves.hpp](late/reserves.hpp) steht `d = 4` für die Prüfung der zweiten, `d = 3` für die dritte und `d = 2` für die vierte Landung. Jedes Abweichen vom Muster erzwingt die volle Prüfung bis zur fünften. Ein verkleinertes lokales Gebiet kann echte Landungen auslassen. Da es keine zusätzlichen Landungen erzeugen kann, fällt ein vorgezogener Abschluss entweder mit der echten vierten Landung samt allen vier Merkmalen zusammen oder die fünfte wurde schon abgesichert. Die Umwandlungsfälle sind in der Materialprüfung getrennt begründet.

## Die neue exakte Reduktion

[Crossings.lean](lean/Crossings.lean) beweist zusammen mit dem [früheren Beweis für R2.H2](../ChessBlackH2) die Äquivalenzen

$$
\mathrm{H2}\iff \text{Verteidigung durch Übertritt 2953}
\iff \text{Verteidigung bis unmittelbar vor Übertritt 2953}.
$$

Die letzte Variante erlaubt nach Übertritt 2.952 weiterhin beliebig viele Züge, die keine Übertritte sind. Im Unterschied dazu könnte ein auf 2.952 Übertritte begrenzter Test direkt nach der letzten Abwehr enden. Für diese schwächere Variante wird keine Äquivalenz behauptet.

**Beweisidee.** Die Reserve zählt alle weißen Figuren auf den Reihen 3 und 4 sowie weiße Türme, Läufer und Damen auf den Reihen 1 und 2. Anfangs ist sie 5. Schwarz kann sie nicht erhöhen. Jeder weiße Übertritt verbraucht eine Einheit. Alle anderen weißen Züge erzeugen höchstens eine Einheit. Der Turmzug bei der Rochade ändert die Reserve nicht. Nach $w$ weißen Zügen und $z$ Übertritten gilt daher für die aktuelle Reserve $R$

$$
0 \le R \le 5 + w - 2z.
$$

Der offizielle Index 11.801 prüft bei Index null kein Matt mehr. Das letzte relevante Matt gegen Schwarz kann im betrachteten Präfix nach dem 5.900. weißen Zug liegen. Also ist $z \le \lfloor(5900+5)/2\rfloor=2952$. Lean führt die Rechnung rückwärts mit dem verbleibenden Index und dem Spieler am Zug. Die Gegenrichtung folgt aus der bereits bewiesenen Äquivalenz von R2.H2 zum schwarzen Nichtverlust. Die Umformung verkleinert die Zahl gezählter Ereignisse. Eine gleich große Reduktion des Suchaufwands folgt daraus nicht.

[Layers.lean](lean/Layers.lean) enthält den ersten Grenzübertritt, den Übergang von einer geschlossenen Stellungsfamilie zur Aussage für vollständige Spielhistorien und die Schlussregel für die Zeit vor dem nächsten Übertritt. [Der zweite Grenzübertritt](crossings/PROOF.md) verwendet ein unter den erforderlichen Antworten abgeschlossenes System von 199.212 lokalen Stellungen.

## Nachprüfen

Die drei Lean-Dateien sind mit Lean und Mathlib 4.33.1 geprüft. Alle neun ausgewiesenen Sätze verwenden nur Standardaxiome. Die [Protokolle](logs) enthalten auch die Schachtests für die Übertritte und die e6-Verfeinerung. Weitere Protokolle stehen beim jeweiligen Quelltext.

Aus dem vorliegenden Verzeichnis bei bereits eingerichtetem Lean- und Mathlib-Pfad, mit GNU C++17 und Python 3 samt `chess==1.11.2` ausführen. Die benachbarten Verzeichnisse desselben Forschungszweigs werden benötigt.

```bash
sha256sum -c SHA256SUMS
bash verify.sh
bash replay.sh
```

Der Schachlauf lässt sich in `crossings`, `early`, `captures`, `late`, `e6` und `examples` aufteilen, etwa mit `bash replay.sh e6`. Für die bereits veröffentlichten Teilbeweise gelten die Anleitungen unter [ChessBlackFive](../ChessBlackFive) und [ChessBlackFour](../ChessBlackFour).
