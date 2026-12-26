# Nicht abgeschlossene Zwischenansätze

Diese Protokolle enthalten absichtlich OPEN bzw. teilweise abgebrochene Suchläufe. Sie sind keine Mattbeweise. Die akzeptierten späteren Tabellen stehen in ../logs. 

- queen_graph.cpp: eingeschränkter stabiler Graph nach dem zweiten Sxe6; der gewählte endliche Graph reichte nicht für beide Phasen.
- third_diag.cpp und rd8_gaps.cpp: direkte einheitliche Antwort nach dem dritten Dxe6 sowie Ta8/c8–d8; mehrere Ereignisse blieben offen. Die akzeptierte adaptive e6-Fallteilung ersetzt diese Versuche.
- return_trade.cpp ohne zusätzliches Argument: Abtausch des schwarzen Springers gegen den verbliebenen weißen Springer nach dem dritten Dxe6, nicht allgemein ausreichend. Mit zusätzlichem Argument wird stattdessen der nachgewiesene frühere Damenabtausch geprüft.
- swT-18-9-0-1-1-3: nicht genügende Zweischritt-Suche direkt nach Tb8. Die getrennte dritte Landung Txb8 erlaubt danach den vollständigen Nachweis.
- Die Dateien diag2-2..7 untersuchen alternative Aufstellungen bzw. Antworten, aber liefern für sich genommen keine vollständige Warteinvariante.
- earlyc6-1: Die späte Sxc6-Klasse ist vollständig, die frühe Übertragung im fünften Zug mit einem konkreten Zusatzzug ließ die Gruppe Lxc6 (12 unmittelbare Zweitlandungen vor …Dd7) offen. Die Resultatzeile fehlt deshalb. Mit zwei konkreten Zusatzzügen wurde die gesamte Familie anschließend in ../logs/earlyc6-1.log geschlossen.
- Die frühe Präfixsuche für Lxa7 im vierten und fünften weißen Zug brach vor einer vollständigen Zählung ab. Das ist keine Aussage über die Erreichbarkeit oder das Ergebnis dieser Stellungen. Die übrigen abgeschlossenen a7-Familien werden getrennt gezählt; die legale Alternative …Txa7 schloss anschließend alle drei frühen Lxa7-Familien (../logs/earlya7-*-BR.log).
- [a7-pinned.pgn](a7-pinned.pgn) enthält einen tatsächlichen legalen Präfix, der zeigt, warum der frühe pauschale Rückschlag …Sxa7 scheitert: Die Dame auf a4 fesselt Sc6 an den König e8. …Txa7 ist legal und erhält den Blockierer c6. Die späte Nxa7-Strategie nach …Dd7 hat dieses Problem nicht. Die frühe alternative Txa7-Suche wurde anschließend erfolgreich abgeschlossen.

- diag2-8 und diag2-9: Nach Txb7 bzw. Dxb7 wählt Schwarz …Tb8. Das ergibt dieselbe schwarze Aufstellung in beiden Ausgangsphasen. Die beschränkte Suche (5 Restlandungen, 3 Restschläge) hat in beiden Wartefällen eine Lücke (`wait 0` = false; Korrektur der früheren Beschreibung); im T-Fall bleiben fünf Ereignisse offen (Txb8, Wegzug des Turms von b7, neue S- oder D-Landung c6, D-Landung e6), im D-Fall vier (Dxb8, D-Landung c6 aus b7, Wegzug der Dame von b7, neue S-Landung c6). OPEN ist eine Suchlücke, nicht erzwungenes Matt.
