# Der Spielwert von Schach

**Forschungszweig von @ipt01titus · 25. Dezember 2026**

Kann jede Seite aus der Grundstellung mindestens ein Remis erzwingen? Die [Hauptfrage bei Left to Solve](https://lefttosolve.com/p/wp-first-move-advantage-in-chess) ist offen. Dieser Zweig enthält vierzehn Untersuchungen und die Prüfungen ihrer Grenzen.

| Untersuchung | Was bewiesen oder getestet wurde |
| --- | --- |
| [R2.H2, alle frühen Zugfolgen bei drei Schlägen](ChessBlackEleven) | Die externe Schachprüfung schließt alle 815 verbliebenen Fälle. Schwarz kann bis einschließlich der sechsten weißen Landung ein Matt verhindern, sofern höchstens drei Landungen schlagen. Die Verbindung der Suche mit den Lean-Regeln bleibt offen. |
| [R2.H2, drei Schläge unter sechs Landungen](ChessBlackTen) | Drei beliebige Schläge sind abgesichert, wenn die erste Landung frühestens im vierten weißen Zug erfolgt oder im dritten Zug mindestens Reihe 6 erreicht. 815 frühe Zugfolgen blieben in diesem Schritt offen. Lean prüft den Übergang zum dritten Schlag. |
| [R2.H2, sechs Landungen mit zwei beliebigen Schlaglandungen](ChessBlackNine) | Schwarz übersteht sechs Landungen, wenn höchstens zwei schlagen. Die externe Schachprüfung erfasst alle frühen und späten Erstlandungen. Lean charakterisiert die offene Fortsetzung beim dritten Schlag. |
| [R2.H2, die sechste Landung mit Schlagbedingung](ChessBlackEight) | Schwarz übersteht sechs Landungen, wenn höchstens eine schlägt. Für 33 späte Damenangriffe gilt das ohne Schlaggrenze. Lean prüft die Zerlegung am zweiten angerechneten Schlag, die Umwandlungsgrenze und eine Beispielpartie. |
| [R2.H2, die fünfte Landung ohne Schlagbedingung](ChessBlackSeven) | Schwarz übersteht auch die fünfte weiße Landung in der schwarzen Hälfte. Lean prüft die Wahl zwischen d7 und f7, die Materialgrenze und die Verknüpfung der Fälle. Externe Schachtests schließen alle e6-Ausnahmen. |
| [R2.H2, Grenzübertritte und die e6-Ausnahme](ChessBlackSix) | Die fünfte Landung ist bis auf vier Schläge in engen Mustern auf e6 und benachbarten Feldern abgedeckt. Eine zweite Verteidigung übersteht zwei echte Grenzübertritte. Lean zeigt die Äquivalenz von R2.H2 zum Schutz durch 2.953 Grenzübertritte. |
| [Fünfter weißer Zug in die schwarze Hälfte](ChessBlackFive) | Schwarz übersteht auch den fünften solchen Zug, wenn höchstens zwei der ersten vier schlagen. Weitere Fälle gelten ohne diese Bedingung. Die Schachsuche läuft in C++. Lean prüft die Aufteilung und eine Beispielpartie. |
| [Zugzahl, Angriffe und R2.H2](ChessBlackFour) | Lean beweist eine gemeinsame Verteidigung bis zum vierten weißen Zug und bis zum ersten weißen Zug mit Ziel auf den Reihen 5 bis 8. Separate C++-Prüfungen reichen bis zum elften weißen Zug bzw. zum vierten Zug mit einem solchen Ziel. |
| [Schwarz und R2.H2](ChessBlackH2) | Lean beweist die Äquivalenz zur schwarzen Verteidigung, die Grenze von 15 eigenen Schlägen und die Gegenbeispiele nach 14. Eine separate Schachsuche prüft alle Eröffnungen bis zum zehnten weißen Zug. |
| [Bis zum vierten Schlagzug](ChessFourCaptures) | Ein computergestützter Beweis sichert beide Farben bis einschließlich des vierten Schlags ab. Lean beweist die Reduktion. C++ prüft die Eröffnung und 2.550 Tabelleneinträge. |
| [Bis zum dritten Schlagzug](ChessThreeCaptures) | Ein computergestützter Beweis sichert beide Farben ab. Lean prüft die dauerhafte Verteidigung für 278 Aufstellungen. Python und C++ prüfen die frühen Angriffe. |
| [Bis zum zweiten Schlagzug](ChessTwoCaptures) | Lean beweist die zweite Stufe für Weiß und Schwarz. Die damalige Verteidigung beginnt mit Sh3 und Sc3 oder den gespiegelten Zügen. |
| [Bis zum ersten Schlagzug](ChessFirstCapture) | Lean beweist für beide Farben eine Verteidigung gegen Matt bis einschließlich des ersten Schlagzugs. Gegen das feste Springermanöver kann der zweite Schlagzug mattsetzen. |
| [Abschnitte bis zum nächsten Bauern- oder Schlagzug](ChessReset118) | Lean beweist die Äquivalenz zum Test mit 118 Abschnitten und die ersten beiden Abschnitte. Eine separate C++-Suche prüft die ersten zehn. |

[Zwei Partien mit Matt im vierten Schlagzug](ChessThreeCaptures/experiment/fourth.pgn) zeigen die Grenze der Strategie für drei Schlagzüge. [Die neuen Beispiele](ChessFourCaptures/experiment/examples.pgn) enthalten beide Auswege und die neue Grundformation. [Drei weitere Beispiele](ChessThreeCaptures/experiment/examples.pgn) zeigen unter anderem, wie die neue Strategie den [früheren Mattfallen](ChessTwoCaptures/experiment/third.pgn) entgeht. Zum ersten Versuch gibt es [vier kommentierte Partien im PGN-Format](ChessFirstCapture/experiment/examples.pgn). Die [Prüfanleitung zum ersten Schlagzug](ChessFirstCapture/README.md#nachprüfen) und die [Prüfanleitung für die 118 Abschnitte](ChessReset118/README.md#reproduzieren) beschreiben den lokalen Aufbau.

Die Abschnitte unterscheiden sich darin, ob ein Bauernzug ohne Schlag den Abschnitt beendet. Ein Abschnitt kann viele Züge und Varianten enthalten. Die jeweilige Anzahl lässt sich daher weder als Spieltiefe in Halbzügen noch als Anteil einer Lösung lesen.
