# Ergebnisse nachprüfen

Die deutsche Übersicht verwendet D für Dame, L für Läufer und S für Springer. Die CSV-Datei verwendet internationale SAN-Notation (Q, B und N). Die JSON-Varianten verwenden SAN oder UCI. Ein positiver Engine-Wert ist aus weißer Sicht angegeben. Ein leerer Wert in der CSV bedeutet, dass diese Suchtiefe im Auswahlverfahren für die Stellung nicht berechnet wurde.

## Legalität und Mattbelege

Python 3 mit dem Paket python-chess prüft die Zugfolgen, alle 21 vollständigen Mattbäume und die Vollständigkeit der aufgeteilten Sechs-Züge-Suche.

```sh
python3 CheckEvidence.py
```

Die erneute Berechnung sämtlicher begrenzter Mattsuchen nutzt zwei eigenständige Implementierungen mit den Zuggeneratoren von Disservin und Stockfish. Der Stockfish-Zuggenerator benötigt dafür keine Stellungsbewertung. Das Archiv Belege.zip im Download enthält die C++-Quellen und die Lean-Abhängigkeiten. Im Forschungszweig liegt es auch im früheren [Belegordner](../Bauernketten-und-Spielwert/Belege.zip). Bei gesetzten Umgebungsvariablen BELEGE (entpacktes Archiv), FORMAL (vorbereitete offizielle formal-conjectures-Arbeitskopie) und DEPS (Verzeichnis für kompilierte Hilfslemmata) lauten die Aufrufe wie folgt.

```sh
python3 "$BELEGE/BuildEngines.py"
python3 CheckEvidence.py --engines "$BELEGE/bin"
python3 "$BELEGE/RebuildLean.py" "$FORMAL" "$DEPS"
sh CheckLean.sh "$FORMAL" "$DEPS"
```

ChessGenevaPawnMatesA bis D enthalten die 21 vollständigen Partiebelege. ChessGenevaPawnFrontier verwendet diese Belege, listet die legalen Antworten auf und beweist die beiden Äquivalenzen und die notwendigen Bedingungen für die 29 Fälle. Die beiden ebenfalls mitgelieferten Module ChessGenevaKnights und ChessGenevaPawns enthalten die vorherige Reduktion. Die neue Aussage ist ein Teilresultat zum offenen Hauptsatz.

## Enginebewertungen nachrechnen

Die Bewertungsdateien stammen von Stockfish 18 Lite Single (WASM) mit einem Thread, ohne Eröffnungsbuch oder Endspieldatenbank. Für die Eröffnungsrangliste wurden 32 MiB Hash benutzt, für die sieben einzeln nachgerechneten Antworten 40 MiB. STOCKFISH_CMD kann z. B. auf «node /pfad/stockfish-18-lite-single.js» gesetzt werden. Die dazugehörige WASM-Datei muss neben der JS-Datei liegen. Mit einer anderen Engineversion können sich andere Bewertungen ergeben.

```sh
python3 Rank.py 350000
python3 Rank.py 4000000 --from-rank rank-350000.json --top 4
python3 Rank.py 24000000 --from-rank rank-4000000.json --top 3
python3 FrontierEval.py
```
