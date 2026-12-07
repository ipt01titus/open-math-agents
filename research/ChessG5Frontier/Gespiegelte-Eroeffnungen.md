# 64 Eröffnungspaare mit einer Verteidigung bis zum Partieende

**Schwarz kann mindestens eine dieser beiden Stellungen bei perfektem Spiel bis zum Ende halten.**

| Stellung A | Stellung B |
|---|---|
| 1.e4 d5 2.exd5 | 1.d3 e5 2.d4 |

Für dieses Paar steht sogar fest: **Wenn Weiß in A einen Sieg erzwingen kann, dann gewinnt Schwarz in B mit 2…exd4.** In B schlägt der schwarze e-Bauer den weißen d-Bauern. Die verbleibende Stellung ist nach Spiegelung der Reihen und Vertauschung der Farben identisch mit A. In A ist Schwarz am Zug, nach dem Schlagen in B ist Weiß am Zug. Alle vier Rochaderechte sind erhalten, das En-passant-Feld ist leer. In beiden Fällen hat der Schlagzug den Halbzugzähler zurückgesetzt. Die formale Prüfung berücksichtigt die frühere Stellungshistorie, Remisansprüche und automatische Partieenden.

Damit ist ein gemeinsamer Weißsieg in beiden Stellungen ausgeschlossen. Der Nachweis lässt offen, welche der beiden Stellungen Schwarz hält. Sie könnten auch beide remis sein.

## Was für die ganze Gruppe gilt

Bei der Suche wurden 3.562 legale Eröffnungsverläufe betrachtet, in denen Schwarz auf seinem ersten Zug einen Bauern zwei Felder vorzieht und Weiß seinen zweiten Zug bereits gemacht hat. Unter den Stellungen nach einem Bauern- oder Schlagzug fanden sich **969 Paare** mit der beschriebenen Farbsymmetrie. In jedem Paar gibt es in einer der beiden Stellungen einen legalen schwarzen Zug, nach dem die andere Stellung mit vertauschten Farben vorliegt. Ein Weißsieg in einer Stellung erzwingt einen Schwarzsieg in der anderen. Ein Remis in einer Stellung schließt einen Weißsieg in der anderen aus.

Ausgewählt wurden **64 Paare ohne gemeinsame Stellung**. Ihre 128 Figurenaufstellungen unterscheiden sich selbst dann noch, wenn man Zugrecht, Uhr und Rochaderechte beim Vergleich weglässt. In jeder Gruppe von zwei Stellungen kann Schwarz mindestens eine halten. Damit sind mindestens 64 der 128 Stellungen bis zum Partieende für Schwarz haltbar. Für diesen Schluss wird kein Ausgang der normalen Grundstellung vorausgesetzt.

Die Suche nach einem Remisbeweis nutzte dieselben Paare als mögliche Widersprüche zwischen angenommenen Weißsiegen. Von den 3.562 Eröffnungsverläufen kommen 1.033 in den gefundenen Paaren vor. Für jeden der acht schwarzen Bauern-Doppelschritte bleiben mehr als 300 Verläufe ohne solchen Widerspruch. Die Paare entscheiden daher den Ausgang der perfekten Partie aus der Grundstellung noch nicht.

## Prüfnachweise

`ChessMirroredPrefixes.scandinavianOrSlow` beweist die Alternative für das konkrete Paar. `ChessMirroredPrefixes.scandinavianWinReverse` beweist den erzwungenen Farbwechsel des Siegers unter der Voraussetzung eines Weißsiegs in A. Der Satz `winsAfterReply` gilt ausdrücklich auch für die Stellung nach dem angegebenen schwarzen Zug. `Chess64Defences` prüft die 64 disjunkten Verlaufspaare. `ChessMirroredValues.bound` prüft die Ergebnisbeziehung für die gesamte Tabelle mit 969 Einträgen. Jedem Remis wird dabei ein halber Punkt für Weiß zugerechnet. Über die zwei Stellungen eines Paares kann Weiß bei perfektem Spiel zusammen höchstens einen Punkt erreichen.

[Alle 64 Paare in deutscher Schachnotation](./64-Eroeffnungspaare.tsv) · [Zusatzpaket mit den Lean-Quellen und Prüfdaten](./Schach-erzwungene-Antworten.zip) · [Was ein Sieg aus der Grundstellung voraussetzt](./Entscheidungsbedingung.md) · [Remisansatz mit 267 Stellungen](./Ergebnis.md)
