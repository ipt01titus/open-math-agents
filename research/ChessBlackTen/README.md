# R2.H2 · Wann darf Weiß unter sechs Landungen dreimal schlagen?

**Schwarz kann aus der Grundstellung ein Matt bis einschließlich der sechsten weißen Landung verhindern, wenn höchstens drei Landungen schlagen und entweder die erste Landung frühestens im vierten weißen Zug erfolgt oder sie im dritten Zug die sechste, siebte oder achte Reihe erreicht.** Damit sind auch sämtliche Erstlandungen mit Schlag erfasst. Die noch offenen Zugfolgen sind unten einzeln verlinkt. Es gibt keinen Beweis für drei beliebige Schlaglandungen in allen Fällen und kein Gegenbeispiel zu [R2.H2](https://lefttosolve.com/p/wp-first-move-advantage-in-chess.R2.H2).

Eine Landung ist jeder weiße Zug mit Ziel auf den Reihen 5 bis 8. Auch ein Zug von h5 nach b5 zählt. Alle Zwischenzüge sind im Rahmen der Spielregeln erlaubt. Beim vierten Schlag endet der Nachweis unmittelbar vor diesem Zug. Kommt es zu keiner sechsten Landung und wird die Schlaggrenze eingehalten, gilt die Aussage bis zum Partieende.

## Ein gemeinsamer Aufbau

Solange die erste Landung ausbleibt, spielt Schwarz **…Sc6, …d6, …Le6, …Sf6, …Dd7** und anschließend Ta8–c8–a8 im Wechsel. Auf die erste Landung reagiert Schwarz nach der bis dahin gespielten Zugfolge. Die [vorige Rechnung](../ChessBlackNine) deckt zwei beliebige Schlaglandungen ab und verwendet denselben Aufbau. Deshalb können wir für die übrigen frühen Fälle diese Verteidigung beibehalten, ohne spätere Weißzüge erraten zu müssen.

**Die erste Landung darf jetzt immer schlagen.** Danach sind zwei beliebige weitere Schläge unter den nächsten fünf Landungen erlaubt. Das gilt auch, wenn die letzten beiden Landungen schlagen. Beginnt Weiß im vierten Zug oder später mit einer Landung ohne Schlag, bleiben alle drei Schläge frei.

| Erste Landung im weißen Zug | Geprüft für drei Schläge | Hier noch offen |
| --- | ---: | ---: |
| 1 | unmöglich | 0 |
| 2 | 0 von 24 | 24 |
| 3 | 215 von 1.006 | 791 |
| 4 | 32.221 von 32.221 | 0 |
| 5 | 950.672 von 950.672 | 0 |
| ab 6, Ta8 | 84 von 84 Paaren aus Figur und Ziel | 0 |
| ab 6, Tc8 | 84 von 84 Paaren aus Figur und Ziel | 0 |

Bis Zug fünf sind es **983.108 von 983.923** konkreten Zugfolgen. Jede endet bei der ersten Landung. Offen sind die **24** Erstlandungen im zweiten Zug und die **791** Erstlandungen auf der fünften Reihe im dritten Zug. Keine davon schlägt. Die beiden späten Zeilen zählen geometrische Eintrittsmöglichkeiten. Diese Zahlen beschreiben die Fallaufteilung für den angegebenen Aufbau. Sie messen weder Gewinnwahrscheinlichkeiten noch den Anteil am Beweis des Spielwerts von Schach.

* [Exakte Liste der offenen Zugfolgen in UCI](logs/remaining.log) und [Aufteilung nach Ziel](logs/frontier.log)
* [Beweisgang mit Zuordnung aller Suchprogramme](SEARCH.md) und [unabhängige Fallzählung](logs/total.log)

Ein Beispiel für die offene Klasse ist **1.e4 Sc6 2.Dh5**. Hier müsste Schwarz sofort eine Fortsetzung für fünf weitere Landungen mit bis zu drei Schlägen wählen. Dass die dritte Schlaglandung bisher nicht allgemein abgesichert ist, liefert Weiß noch keinen erzwungenen Mattangriff.

## Was Lean beweist

[ThreeStrikes.lean](lean/ThreeStrikes.lean) verwendet die ursprünglichen Spielhistorien. `Holds r c g` bedeutet Schutz ab der Partiegeschichte `g` für noch `r` Landungen und höchstens `c` Schläge.

* `entrance` trennt den Aufbau vor der ersten Landung von der Verteidigung danach. `first_free_of_three` und `first_free_two` ordnen die Aussage mit freier erster Landung zwischen drei und zwei beliebigen Schlaglandungen ein.
* `one_more` charakterisiert den Übergang von einer Schranke C auf C + 1 für beliebige Landungsgrenzen R. Eine gemeinsame Verteidigung für C muss bei jedem zulässigen zusätzlichen Schlag selbst noch Matt ausschließen und die verbleibenden Landungen ohne weiteren Schlag absichern.
* `exact_three` wendet dies auf sechs Landungen an. Nach einer ersten Landung ohne Schlag beginnt der Test mit fünf Landungen und zwei Schlägen. **Beim dritten Schlag** muss dieselbe Verteidigung eine Fortsetzung für noch **null, eine oder zwei** Landungen ohne Schlag ermöglichen. Die Null schließt Matt durch den dritten Schlag selbst aus. Die Zwischenzüge bleiben frei.

Die [Axiomenprüfung](logs/ThreeStrikes.log) zeigt nur die drei zugelassenen Standardaxiome oder Teilmengen davon. Die Schachargumente für die konkreten Stellungen stammen aus den C++-Programmen. Ihre Übereinstimmung mit den Lean-Regeln ist nicht formal bewiesen. Insbesondere gibt es hier keinen Lean-Beweis von `FirstFree`, `Three` oder `H2`. Die frühere [Äquivalenz](../ChessBlackFour/lean/Landings.lean) verbindet H2 mit 5.899 Landungen ohne Schlagbedingung.

## Nachprüfen

Die Verzeichnisse unter `research` müssen nebeneinander liegen. Die folgenden Befehle laufen in `research/ChessBlackTen`.

```bash
sha256sum -c SHA256SUMS
bash replay.sh --quick
bash replay.sh
bash verify.sh
```

Der kurze Lauf prüft die Protokolle und wiederholt die unabhängigen Python-Zählungen. Der vollständige Lauf übersetzt die C++-Programme und berechnet die Prüffälle erneut. Für die früheren Zweischlagfälle gibt es den eigenen [Prüflauf](../ChessBlackNine/replay.sh). Verwendet wurden g++ 14.2.0 mit C++17, Python 3.12 und `chess==1.11.2`.

Die Schachprotokolle stammen aus Einzelläufen, teils mit getrennt berechneten Abschnitten. Der zusammengeführte lange Lauf wurde nicht nochmals vollständig ausgeführt. Der kurze Lauf und der vollständige Lean-Aufbau mit Lean 4.33.1 und Mathlib auf `LEAN_PATH` wurden geprüft. Die ursprüngliche Aufgabe enthält den offenen Hauptsatz mit einem Platzhalter. Der Lean-Lauf warnt dort. Keiner der acht hier geprüften Sätze verwendet diesen Platzhalter. Aus `Initial` werden nur die unveränderten Definitionen von `Region` und `original` gebraucht.
