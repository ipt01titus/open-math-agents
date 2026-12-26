# Vollständige Abdeckung der 4.160 frühen Dxb7-Verläufe

Erstes weißes Zugziel in der oberen Bretthälfte: Dxb7 im fünften Zug, nach …Sc6, …d6, …Le6, …Sf6. Es verbleiben fünf Landungen und drei Schläge. Zuerst …Ta8–b8. Die Eröffnungszählung ergibt 49 Klassen mit insgesamt 141.247 legalen weißen unmittelbaren Folgezügen. Die generische Anfangstabelle liefert 40 PASS und neun OPEN. Drei der neun offenen Zeilen (Da6, Sxc6, Sxe6) sind bei höherem Suchbudget vollständig abgeschlossen; sechs erfordern besondere Behandlung. Alle Tabellen sind konservative Überapproximationen.

| Ereignis | Schwarze Antwort | Nächste vollständige Ereignismenge / Rest |
| --- | --- | --- |
| Weißer Außenzug ohne Damenrückzug | …Txb7 | 63/63 neue obere Ereignisse; Warteübergabe …Dd7 an alte abgeschlossene Phase |
| Rückzug der Dame | …Tb6 | 80/80 neue obere Ereignisse; Warteübergabe …Dd7 an alte abgeschlossene Phase (gleicher abstrakter Materialstand wie beim Turmrückzug) |
| Dxb8+ | …Dxb8 | 64/65; die einzige abstrakt offene Folge Txb8 tritt in keinem der 95.504 tatsächlichen darauffolgenden legalen Züge auf |
| Dxc6+ | …Dd7 | 70/74; die scheinbar offene Turmrücknahme auf b8 tritt in keinem konkreten Verlauf auf; Dxd7, Sxd6, Sxf6 bleiben |
| Dxc6+ …Dd7 Dxd7+ | …Lxd7 | 71/72; für alle 4.160 so entstehenden Verläufe gibt es keinen unmittelbaren weißen Txb8-Schlag |
| Neuer Lxc6 oder Sxf6 nach Dxb7 …Tb8 | genaue Beobachtung | siehe vier Zustände unten |

Die vorherigen 150.530 konkreten weißen Folgezüge im Dxc6-Zweig sind vollständig aufgezählt. Bei den Folgetabellen zählen auch Außenzüge: Es handelt sich nicht um eine Suche mit festem Gesamtzuglimit. Die Warte- und Abgangsfälle führen in generische vollständige Restinvarianten. Die erste Damenlandung kann frühestmöglich auch in anderen Zügen stattfinden; diese Untersuchung betrifft ausschließlich W5.

## Die letzten 45 konkreten Unterfälle

Die unabhängige Enumeration `audit_queen.py` deckt die 45 ganzeröffneten Verläufe in `early-queen-fixtures.json` exakt ab. Diese ergeben zehn unterschiedliche tatsächliche Stellungen (mit Restbudgets), aber nur vier unterschiedliche Eingaben in den **konservativen** Beobachtungssolver `concrete_early.cpp`. Der schwarze Kern, die weißen oberen Figuren, das Material und die sechs genau beobachteten äußeren Figuren (alle materiell begrenzten weißen Figuren und der b-Bauer), Restbudget und sogar Rochaderechte und en-passant-Feld sind gleich innerhalb jeder Beobachtungsklasse. Nur nicht beobachtete c-/g-Bauern variieren. Die Abstraktion lässt diese Bauern ohnehin an allen zulässigen Orten zu. Folglich gilt eine erfolgreiche bedingte Fortsetzung für die gesamte Klasse, nicht nur für die gewählte repräsentative Stellung.

| Letztes weißes Ereignis | Verbleibende Landungen / Schläge | Verteidigungszug | Repräsentant der Eingabeklasse |
| --- | --- | --- | --- |
| Dxc6+ …Dd7 Sxf6 | 3 / 1 | …exf6 | 0 |
| Dxc6+ …Dd7 Sxd6 | 3 / 1 | …cxd6 | 1 |
| Sxf6 direkt nach Dxb7 …Tb8 | 4 / 2 | …gxf6 | 2 |
| Lxc6 direkt nach Dxb7 …Tb8 | 4 / 2 | …Ld7 | 20 |

Das konkrete Protokoll enthält positive Ergebnisse für alle vier Beobachtungsklassen. Bei Lxc6 werden alternative generische Suchversuche abgebrochen, bevor die positive beobachtungsabhängige Antwort gefunden wird. Ein solcher Abbruch ist kein PASS und geht nicht als Prämisse in das erfolgreiche Zertifikat ein. Der unabhängige Audit prüft die tatsächliche Legalität des zertifizierten ersten schwarzen Zugs **für jeden der 45 Zugverläufe** sowie dessen universelle unmittelbare Königssicherheit in der entsprechenden Abstraktion. Die rekursiven C++-Zertifikate selbst werden durch die C++-Wiederholung, nicht durch python-chess oder Lean, geprüft.

Alle 4.160 Dxb7-Erstschlagverläufe im fünften Zug sind damit für die sechs-Landungen-/vier-Schlag-Garantie geschlossen. Zusammen mit den 119 ebenfalls neu geschlossenen frühen Turmverläufen und den vorher abgeschlossenen 78.707 ergibt sich **82.986 / 82.986** im fünften Zug. Für die Züge drei bis fünf sind es 84.552 / 85.020; 468 bleiben offen. Die Anzahl zählt Zugfolgen, nicht unterschiedliche Brettstellungen und schon gar nicht einen prozentualen Beweis von R2.H2.

Reproduktion: `python ChessBlackSixteen/replay-queen.py` und `python ChessBlackSixteen/audit_queen.py` aus dem gemeinsamen Forschungsordner mit den früheren ChessBlack-Verzeichnissen; python-chess ist erforderlich. Das [Audit-Protokoll](logs/audit-queen.log) dokumentiert die unabhängige Prüfung. Die vollständige formale Übertragung der C++-Rekursion auf OMA.Game ist weiterhin offen.
