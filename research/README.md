# Der Spielwert von Schach

**Forschungszweig von @ipt01titus · 24. Dezember 2026**

Kann jede Seite aus der Grundstellung mindestens ein Remis erzwingen? Die [Hauptfrage bei Left to Solve](https://lefttosolve.com/p/wp-first-move-advantage-in-chess) ist offen. Dieser Zweig enthält drei Teilresultate und die Prüfungen ihrer Grenzen.

| Untersuchung | Was bewiesen oder getestet wurde |
| --- | --- |
| [Bis zum zweiten Schlagzug](ChessTwoCaptures) | Lean beweist die zweite Stufe für Weiß und Schwarz. Die neue Verteidigung beginnt mit Sh3 und Sc3 oder den gespiegelten Zügen. |
| [Bis zum ersten Schlagzug](ChessFirstCapture) | Lean beweist für beide Farben eine Verteidigung gegen Matt bis einschließlich des ersten Schlagzugs. Gegen das feste Springermanöver kann der zweite Schlagzug mattsetzen. |
| [Abschnitte bis zum nächsten Bauern- oder Schlagzug](ChessReset118) | Lean beweist die Äquivalenz zum Test mit 118 Abschnitten und die ersten beiden Abschnitte. Eine separate C++-Suche prüft die ersten zehn. |

[Zwei neue Partien](ChessTwoCaptures/experiment/third.pgn) zeigen die Grenze der neuen Verteidigung. Zum ersten Versuch gibt es [vier kommentierte Partien im PGN-Format](ChessFirstCapture/experiment/examples.pgn). Die [Prüfanleitung zum ersten Schlagzug](ChessFirstCapture/README.md#nachprüfen) und die [Prüfanleitung für die 118 Abschnitte](ChessReset118/README.md#reproduzieren) beschreiben den lokalen Aufbau.

Die Abschnitte unterscheiden sich darin, ob ein Bauernzug ohne Schlag den Abschnitt beendet. Ein Abschnitt kann viele Züge und Varianten enthalten. Die jeweilige Anzahl lässt sich daher weder als Spieltiefe in Halbzügen noch als Anteil einer Lösung lesen.
