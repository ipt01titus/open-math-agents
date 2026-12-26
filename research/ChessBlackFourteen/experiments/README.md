# Gegenbeispiel und offene Versuche

- b7-double-rook-mate.pgn: echte legale Partie gegen die spezielle Antwortfolge …Tb8, …Sxb8. Nicht gegen eine frei gewählte schwarze Strategie. Unabhängig geprüft in audit.py, formal geprüft in ../lean/B7Live.lean.
- qdepart-alt14-*.log: Nach einem Wegzug der weißen Dame von b7 reichen die getesteten pauschalen Antworten mit dem schwarzen Damenturm, der Dame oder dem Springer für den generischen Resttest nicht. Ein OPEN kann eine zu grobe Überapproximation oder eine Suchgrenze bedeuten. Auch der direkte Außentausch des Turms gegen die zurückgezogene Dame war mit der benutzten Invariante nicht abgeschlossen.
- rDirectMany-18,1.log: Nach Txb7 …Tb8 Txb8+ …Sxb8 bleiben sechs unmittelbare Ereignisgruppen offen. Die PGN-Partie widerlegt diese pauschale Rücknahme tatsächlich.
- rQc6Pair-*.log: Bei der Kette Txb7, Dxc6, Txb7, Tb8 bleiben im beobachteten hellfeldrigen Läuferfall g4/h3 auch die getesteten zusätzlichen Einzelspringerbeobachtungen offen. Kein Nachweis eines erzwungenen Matts.
- Ein einziger großer Lean-Entscheidungsterm über die gesamte Partie und ein universeller Test aller schwarzen Züge der Schlussstellung waren zu speicherintensiv. Die erfolgreich geprüfte Fassung verwendet flache Aufstellungen, einen allgemeinen Lebendigkeitsbeweis und eine kleine vollständige Liste potentieller Antworten auf die konkrete Schachlinie.
