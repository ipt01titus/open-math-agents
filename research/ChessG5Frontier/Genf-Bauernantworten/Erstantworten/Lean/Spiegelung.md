# Wie oft darf Schwarz die weißen Züge spiegeln?

**Auf der f-Linie reicht die fünfte gespiegelte Antwort, um Schwarz in ein erzwungenes Matt zu führen.** In der bisher geprüften Variante spielte Schwarz auch den sechsten Zug spiegelbildlich. Hier hat Schwarz nach dem fünften Zug wieder die freie Wahl.

**1. f3 f6 2. Kf2 Kf7 3. e4 e5 4. Ke3 Ke6 5. De2 De7 6. Dc4+**

| Alle legalen Antworten | Erzwungenes Matt |
|---|---|
| 6…Kd6 | 7. Dd5# |
| 6…d5 | 7. Dxd5# |

[MirrorFive.lean](MirrorFive.lean) belegt den Weißsieg für sechs Zugfolgen mit diesem Schluss. Der Satz `eight` liefert für jede der acht Linien ein legales Beispiel. Weiß eröffnet mit einem einfachen Bauernzug und verzichtet im zweiten Zug darauf, denselben Bauern ein weiteres Feld vorzustellen. Schwarz hat jeden weißen Zug durch Vertauschung der Farben und der Reihen gespiegelt. Nach höchstens fünf Zugpaaren hat Weiß gegen beliebige Verteidigung eine Gewinnstrategie.

## Scharfe Grenze für ein Matt bis zum siebten weißen Zug

Für die Auszählung beginnt die Partie mit einem vorgegebenen weißen Bauern-Einzelschritt. Schwarz spiegelt bis zum vereinbarten Zug, sofern der jeweilige Spiegelzug legal ist. Beim ersten unmöglichen Spiegelzug endet die Verpflichtung sofort und endgültig. Weiß spielt im zweiten Zug einen anderen Zug als die Vollendung des ersten Bauern-Doppelschritts. Ab dem Ende der Spiegelpflicht verteidigt sich Schwarz frei. Untersucht wird, ab wie vielen verpflichtenden Spiegelzügen Weiß ein Matt bis einschließlich des siebten weißen Zuges erzwingen kann.

| Erste Linie | Kleinste Zahl | Beispiel bis zum erzwungenen Gewinn |
|---|---:|---|
| a, b, c, d, e, g, h | 4 | 1. a3 a6 2. c4 c5 3. Da4 Da5 4. Dc6 Dc3 5. Dxc8# |
| f | 5 | 1. f3 f6 2. Kf2 Kf7 3. e4 e5 4. Ke3 Ke6 5. De2 De7 |

Nach fünf vollständig ausgeführten Spiegelpaaren gibt es insgesamt 2.993.823 legale Zugfolgen unter der angegebenen Einschränkung. Davon erlauben 3.093 ein sofortiges Matt und weitere 388 ein erzwungenes Matt binnen zweier weißer Züge. Auf der f-Linie gibt es 210.031 solcher Folgen, kein sofortiges Matt und genau sechs Fälle mit Matt in zwei.

Die Suchprogramme zählen für jedes k von 1 bis 5 alle vollständig gespiegelten Anfangsfolgen von k Zugpaaren. Anschließend prüfen sie die Möglichkeit eines erzwungenen weißen Matts in höchstens 7−k weiteren weißen Zügen. Wer den Spiegelzwang durch einen Zug mit illegalem Spiegelbild früher beendet, müsste bereits nach dem kürzeren vollständig gespiegelten Anfang eine Mattstrategie gegen freie Verteidigung besitzen. Solche Fälle werden daher bei den kürzeren Anfängen erfasst. Bei k=1 wurde auch die ausgeschlossene Bauernfortsetzung zugelassen. Der dortige negative Befund gilt deshalb auch bei der Einschränkung.

Die Untergrenzen und die Anzahl der Folgen stammen aus der vollständigen endlichen Suche. [CheckMirrors.py](CheckMirrors.py) spielt sämtliche gefundenen Gewinnvarianten einschließlich aller Verteidigungszüge und Remisansprüche mit python-chess nach. Die positiven Beispiele für jede Linie werden zusätzlich in Lean geprüft. Die Verallgemeinerung auf beliebige schwarze Eröffnungsstrategien bleibt offen.

## Nachrechnen

BELEGE bezeichnet das frühere entpackte Paket mit den Verzeichnissen engines und vendor. Im Ordner dieser Datei ausführen.

```sh
c++ -std=c++17 -O3 -DNDEBUG -I"$BELEGE/engines" -I"$BELEGE/vendor/disservin" Forcing.cpp -o forcing
python3 CheckMirrors.py ./forcing | diff -u CheckMirrors.txt -
```

[Prüfprotokoll](CheckMirrors.txt) mit k, Bauernlinie, Anzahl der Zugfolgen und den Anzahlen der Mattzwänge in genau einem, zwei und gegebenenfalls weiteren weißen Zügen.
