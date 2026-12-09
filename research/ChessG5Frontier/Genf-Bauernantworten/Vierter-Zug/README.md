# Der vierte Zug nach den sieben offenen Antworten

Nach 1. e4 e5 2. Dh5 c5 3. Dxe5+ kann Weiß gegen jede der drei legalen schwarzen Antworten einen Materialvorsprung sichern. Die folgende Tabelle zählt nach dem vierten schwarzen Zug. In jeder Zeile gibt es genau einen weißen Zug, der den angegebenen Vorsprung gegen jede Antwort sichert.

| Dritter schwarzer Zug | Vierter weißer Zug | Material nach dem vierten schwarzen Zug |
|---|---|---|
| 3. … Se7 | 4. Dxc5 | Acht gegen sechs Bauern. Beide Seiten besitzen noch alle Offiziere. |
| 3. … Le7 | 4. Dxg7 | Acht gegen sechs Bauern. Beide Seiten besitzen noch alle Offiziere. |
| 3. … De7 | 4. Dxe7+ | Beide Damen sind vom Brett. Weiß hat acht gegen sieben Bauern. Alle übrigen Figuren sind vorhanden. |

Die unbegrenzte Folgerung lautet: Falls Schwarz mit der festen Antwort …c5 jeden der 29 weißen zweiten Züge mindestens remis halten kann, muss Schwarz auch wenigstens eine dieser 49 Folgestellungen mindestens remis halten. Es gibt je 23 Antworten nach 4. Dxc5 und 4. Dxg7 sowie drei nach 4. Dxe7+. Der Satz verwendet die vollständige Spielgeschichte einschließlich der Remisansprüche. Der Ausgang jeder dieser drei Hauptvarianten bei perfektem Spiel bleibt offen. [Formaler Satz](ChessGenevaMaterialFrontier.lean)

## Die Drohung gegen den Turm auf h8

Nach 3. … Le7 4. Dxg7 ist **4. … Lf6 die einzige der 23 Antworten**, die Weiß daran hindert, bis nach dem fünften schwarzen Zug einen Vorsprung von mindestens sechs Materialpunkten zu erzwingen. Der Läufer greift die Dame g7 an und deckt h8, sobald die Dame g7 verlässt. Bei jeder anderen Antwort spielt Weiß 5. Dxh8. Selbst nach der besten schwarzen Erwiderung ergibt sich ein Vorsprung von wenigstens sechs Punkten. Nach 4. … Lf6 kann Weiß mit 5. Dg3 mindestens einen Punkt sichern. Schwarz kann diesen Zwischenstand gegen jeden fünften Zug auf höchstens einen Punkt begrenzen. Die Stellung kann sich beim nächsten Schlagzug bereits erheblich ändern. [Lean-Beweis](ChessGenevaFifthB.lean) · [Alle 49 Fortsetzungen](Fuenfter-Zug.csv)

Zwei Zweige führen tatsächlich zum Matt. Nach 4. … Dc7 5. Dxh8 Kd8 erzwingt Weiß 6. Dxg8+ Lf8 7. Dxf8#. Nach 4. … Lf8 5. Dxh8 Ke7 setzt 6. De5# sofort matt. Beide Varianten wurden einschließlich ihrer Zugvorgeschichte in Lean geprüft. [Mattbeweise](ChessGenevaRookWins.lean)

## Der Gegenversuch mit …g5

Nach 1. e4 e5 2. Lc4 g5 3. Dh5 sind vier schwarze Antworten aus der vorigen Untersuchung offen. Die besten von Weiß erzwingbaren Materialstände nach dem vierten schwarzen Zug betragen 0 nach …Sh6, 0 nach …De7, −1 nach …Df6 und 0 nach …d5. Jeder Wert verwendet einen festen Messzeitpunkt und alle legalen Züge beider Seiten.

Nach 3. … Df6 4. Sc3 führt allein 4. … Dxf2+ zu materiellem Vorteil für Schwarz. Nach 5. Kxf2 hat Weiß die schwarze Dame und acht Materialpunkte Vorsprung. Damit liefert dieselbe Variante bei zwei aufeinanderfolgenden Halbzügen die Werte −1 und +8. Ein Materialwert allein entscheidet den Ausgang bei perfektem Spiel nicht. [Lean-Beleg](ChessGenevaQueenCapture.lean)

## Methode und Nachprüfung

Beim Materialvergleich zählen Bauern 1, Springer und Läufer 3, Türme 5 und Damen 9. Ein Wert von +2 bedeutet zwei Materialpunkte für Weiß. Der Wert entsteht durch Maximierung über Weiß' Zug und Minimierung über alle legalen schwarzen Antworten. Die drei weißen Schlüsselzüge im ersten Abschnitt wurden auch auf Eindeutigkeit geprüft. Die 49 Zeilen der CSV enthalten die zusätzlich in Python berechneten Einzelwerte nach dem fünften schwarzen Zug. Die Lean-Beweise sichern die im Text genannten Schranken und Mattbehauptungen.

Die beiden unabhängigen Mattsuchen schließen in allen sieben Stellungen direkt nach dem dritten schwarzen Zug ein erzwungenes Matt durch Weiß in den folgenden sechs weißen Zügen und durch Schwarz in den folgenden fünf schwarzen Zügen aus. Diese Aussage über alle sieben Wurzeln verträgt sich mit den beiden späteren Mattstellungen, die zusätzliche Entscheidungen von Schwarz voraussetzen.

Die Dateien dieses Ordners bauen auf den [Belegen zur vorigen Analyse](../README.md) und den dort beschriebenen Lean-Abhängigkeiten auf. In einem vorbereiteten Projekt prüft der folgende Aufruf die neuen Module zusammen mit den Vorgängermodulen. Die beiden Argumente sind die vorbereitete formal-conjectures-Arbeitskopie und der Verzeichnisname der kompilierten älteren Hilfslemmata.

```sh
sh CheckLean.sh "$FORMAL" "$DEPS"
```

Mit Python 3 und python-chess lassen sich die zwei vollständigen Materialauswertungen erneut erzeugen und mit den gespeicherten Werten vergleichen. Für die erneute Mattsuche sind die Programme Probe und ProbeIndependent aus dem vorigen Belegpaket erforderlich.

```sh
python3 TwoPly.py
python3 Extend.py
python3 CheckData.py
python3 CheckMates.py "$BELEGE/bin"
python3 RookMates.py "$BELEGE/bin"
```

[Lokale Kernelprüfungen](Lean-Pruefung.txt) · [Offizielle Aufgabenstellung](https://lefttosolve.com/p/wp-first-move-advantage-in-chess). Der Modellkontingentverbrauch ist unbekannt.
