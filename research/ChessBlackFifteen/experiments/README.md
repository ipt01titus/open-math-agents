# Diagnostische Ansätze, nicht Teil der positiven Beweiskette

Die Suche nach einem erneuten stabilen Wartepaar war entscheidend. In der ersten getrennten Prüfung mit 4 Millionen Cache-/Suchaufrufen pro Ereignis meldete Tb6 zwei, Tb7 sechs OPEN-Fälle (sämtlich mit Cutoff), siehe rb6.log und rb7.log. Die erneute vollständige Prüfung mit je 40 Millionen Aufrufen schloss alle 163 Ereignisse. Eine OPEN-Zeile ist nur das konservative Fehlschlagen dieses hinreichenden Tests, kein Gegenbeweis.

Der alternative sofortige Damenschlag mit dem Turm aus b8 lässt den schwarzen Turm in der weißen Hälfte. Das Modell return_rook.cpp prüft die Rückkehrmöglichkeit nach einer unmittelbaren neuen weißen Landung. Mit 4 Millionen Aufrufen schloss es 63 von 65 modellierten Landungen; zwei künstliche/überapproximierte Fälle blieben offen. Es schließt insbesondere nicht den möglichen sofortigen weißen Gegenschlag auf den Außenturm ab. Auch der dauerhafte Verzicht auf den Springer c6 bzw. den Läufer e6 nach einem Damenschlag wurde mit trade_minor.cpp nicht vollständig zertifiziert. Diese Tauschansätze wurden nicht als Beweis verwendet.

Kompilierung, wenn das aktuelle Verzeichnis der gemeinsame Forschungsordner ist:

```bash
g++ -std=c++17 -O3 -DMANY_INTRUDERS -DALL_N \
  -IChessBlackFourteen/search -IChessBlackThirteen/search \
  -IChessBlackTwelve/search -IChessBlackEleven/search \
  -IChessBlackTen/search -IChessBlackNine/search -IChessBlackFive/search \
  ChessBlackFifteen/experiments/depart_diag.cpp -o /tmp/depart_diag
/tmp/depart_diag 33 1 17 5 3 4000000
/tmp/depart_diag 33 1 9 5 3 4000000
```

Analog für return_rook.cpp und trade_minor.cpp; die Tauschläufe verwendeten auch TIGHT_WATCH. Aufrufe: return_rook land 4000000; trade_minor 18 -1 -1 0 40000000 bzw. trade_minor 20 -1 -1 0 40000000.
