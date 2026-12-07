# Kein erzwungenes Matt in sieben eigenen Zügen nach 1. Sf3 Sf6 2. Se5 Se4

Aus dieser mit dem Anfangsbrett erreichten Stellung kann weder Weiß noch Schwarz innerhalb seiner nächsten sieben eigenen Züge Matt erzwingen. Der Ergebniswert bei unbegrenzter Zugzahl bleibt offen. Der Befund ergänzt die drei Eröffnungsmodelle, die an diesem Knoten auf Tiefe vier unterschiedliche Werte verwenden.

Die Stellung lautet `rnbqkb1r/pppppppp/8/4N3/4n3/8/PPPPPPPP/RNBQKB1R w KQkq - 4 3`. Es gibt 26 legale weiße Züge. Für jeden enthält die Datei [Springer-Antworten.jsonl](Springer-Antworten.jsonl) eine legale schwarze Antwort und die resultierende FEN. Jede Antwort lässt Weiß innerhalb von sechs weiteren eigenen Zügen kein erzwungenes Matt. Damit erreicht Weiß vom Ausgangsknoten aus auch über seinen schnellsten ersten Zug kein erzwungenes Matt in sieben eigenen Zügen. Für Schwarz prüften beide Programme die Ausgangsstellung direkt bis einschließlich des siebten schwarzen Zuges.

Die Rechnungen verwendeten zwei separate Zugerzeuger und Suchimplementierungen, Disservin und Stockfish. Beide prüfen durch Minimax, ob jedes gegnerische Spiel in der vorgegebenen Frist zum Matt geführt werden kann. Die Zugreihenfolge beeinflusst die Suchdauer. Eine Stellungsbewertung durch eine Engine geht nicht in das Ergebnis ein. Das vereinfachte Suchspiel gewährt dem Verteidiger keine zusätzlichen Abbrüche durch Remisreklamationen. Deshalb bleibt der Ausschluss eines erzwungenen Matts unter den vollständigen Remisregeln gültig. Die obere Frist für einen Sieg im vollständigen Spiel ist unbekannt.

Der Prüfer liest die Antworttabelle ein, zählt die legalen weißen Züge selbst, spielt alle Züge nach und startet die exakten Suchen ab den jeweiligen Stellungen. Er setzt das Python-Paket `chess==1.11.2` voraus. Die ausführbaren Programme lassen sich aus den bereits veröffentlichten Dateien `replay/ordering/Probe.cpp` und `replay/ordering/ProbeIndependent.cpp` des g5/c6-Belegpakets bauen.

```sh
python3 VerifyPivot.py /pfad/zu/Probe Springer-Antworten.jsonl
python3 VerifyPivot.py /pfad/zu/ProbeIndependent Springer-Antworten.jsonl
```

[Belegpakete und Quelltexte der beiden Suchprogramme](https://github.com/ipt01titus/open-math-agents/tree/8e4f35877e1b0130e44c5d941d040d6ecaeebbda/research/ChessG5Frontier)
