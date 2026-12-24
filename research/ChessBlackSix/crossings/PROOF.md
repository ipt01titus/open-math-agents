# Bis einschließlich zum zweiten Grenzübertritt

## Was gezählt wird

Für einen Grenzübertritt muss der weiße Zug auf den Reihen 1 bis 4 beginnen und auf den Reihen 5 bis 8 enden. Der Weg der Figur ist unerheblich. Ein weißer Springer, der von f3 nach e5, dann nach c6 und zurück nach e5 zieht, hat bisher einmal die Grenze überschritten. Zieht er zurück nach f3 und dann wieder nach e5, sind es zwei Übertritte. Der letzte Zug selbst ist noch auf Matt zu prüfen.

**Ergebnis.** Schwarz kann ab der Grundstellung ein Matt durch Weiß bis einschließlich zum zweiten Grenzübertritt verhindern. Bleibt dieser aus, gilt die Garantie bis zum Partieende. Die Strategie ist für die beiden Übertritte gemeinsam. Sie hat einen anderen Beginn als die Verteidigung für fünf Landungen.

## Ein überprüfbares Kriterium

[Layers.lean](../lean/Layers.lean) beweist `closed_sound`. Eine Familie von Stellungen mit Weiß am Zug genügt. Die Grundstellung muss dazugehören. Auf jeden legalen weißen Zug darf kein Matt folgen. Vor Erreichen des Limits muss Schwarz, sofern ein Zug existiert, einen legalen Zug zurück in die Familie mit angepasstem Zähler finden. Nach dem letzten Übertritt genügt Mattfreiheit. Das Lemma überträgt diese Aussagen auf die vollständigen Spielhistorien. Bei fehlender Zugmöglichkeit ohne Matt ist die Partie patt. Frühere Remisgründe schaden Schwarz nicht.

Die folgende Rechnung prüft hinreichende Bedingungen für dieses Kriterium. Ihre Übertragung auf die Zugregeln ist ein mathematisches Argument mit externem Programm. Die C++-Rechnung ist nicht im Lean-Kernel ausgeführt.

## Die erste Phase

Schwarz spielt bei ausbleibendem Übertritt Sf6, e6, Sc6, d6. Dann pendelt die Dame zwischen d8 und d7. Die vier ersten weißen Züge werden am vollständigen Brett durchlaufen. Alle frühen ersten Übertritte werden einzeln berücksichtigt. Die Zahl der Vorgeschichten umfasst nur solche ohne früheren Übertritt.

| Weiß am Zug | Vorgeschichten | Erste Übertritte | Davon mit zusätzlicher Vollbrettsuche |
|---|---:|---:|---:|
| 1 | 1 | 0 | 0 |
| 2 | 20 | 24 | 4 |
| 3 | 421 | 1.002 | 5 |
| 4 | 9.354 | 32.256 | 309 |

In 217.801 Zugfolgen erreicht Weiß den fünften Zug ohne bisherigen Übertritt. Beide Stellungen des Damenpendels erlauben eine Antwort auf jeden geometrisch möglichen ersten Übertritt. Vor dem ersten Übertritt kann keine weiße Figur in der schwarzen Hälfte stehen, wie auch die Lean-Lemmata `home` und `no_entry` zeigen. [count.py](count.py) zählt die frühen Fälle und prüft die schwarzen Eröffnungszüge mit python-chess unabhängig nach. Der Abgleich betrifft die Eröffnung, nicht die anschließende Strategie.

Für 318 erste Übertritte verlangt das Programm zusätzliche konkrete Antworten. `defended` prüft legale schwarze Züge, `next` alle legalen weißen Antworten. Nach dem zweiten Übertritt wird nur noch auf Matt geprüft. Ansonsten darf diese Vollbrettsuche ausschließlich bei einer erfolgreichen Übergabe an eine der folgenden lokalen Prüfungen enden. Für Übertritte im zweiten weißen Zug reichen bis zu zwei zusätzliche weiße Züge, für die übrigen einer.

## Wie die lokale Prüfung funktioniert

Im Programm ist a8 das Feld 0. Die schwarzen Figuren gehören intern zur Seite 0. Das Gebiet umfasst alle 32 Felder der Reihen 5 bis 8 und wird hier nie verkleinert. Alle schwarzen Figuren bleiben darin. Ein legaler weißer Zug kann innerhalb des Gebiets daher höchstens eine weiße Figur hinterlassen, solange nur der erste Übertritt erfolgt ist.

* `Home::safe` verlangt Sicherheit gegen bekannte Angreifer und jede Außenbelegung. Dafür müssen die ersten erreichbaren Außenfelder auf allen offenen Strahlen und alle möglichen Springerquellen ausgeschlossen sein. Angrenzende Bauern und Könige sind durch die Strahlen mit erfasst. Blockaden durch die bekannte weiße Figur gehen in diese Prüfung ein.
* `lastEntry` prüft jedes mögliche Ziel, auch wenn dort kein Schach erwartet wird. `inbound` berücksichtigt die aus dem Außenraum möglichen Figurentypen und bei Bauern die Unterscheidung zwischen Vorstoß und Schlag. Ein König kann kein von Schwarz angegriffenes Zielfeld betreten. Eine weiße Rochade bleibt vollständig außerhalb. Ein Doppelschritt kann Weiß nur auf Reihe 4 bringen. Die schwarzen Fortsetzungen vor einem lokalen Übergang und in der lokalen Prüfung erlauben keinen weißen En-passant-Schlag.
* `Home::lives` verlangt Sicherheit oder eine konkrete Abwehr durch einen sicheren Schlag oder einen sicheren stillen Zug. Die für die Antwort verwendeten schwarzen Wege bleiben vollständig im Gebiet. Genügt keine dieser Möglichkeiten, kommt die betreffende Stellung als Beleg nicht in Betracht.
* Ist nach dem ersten Übertritt keine weiße Figur mehr im Gebiet, genügt `finalStage`. Schwarz wechselt reversibel zwischen zwei Stellungen, die beide `lastEntry` erfüllen. Das deckt alle Wartezüge außerhalb ab. Ein schwarzer Bauernzug kommt für dieses Pendel nicht infrage.

## Eine weiße Figur kann beliebig lange bleiben

`family` erzeugt einen Vorrat möglicher schwarzer Aufstellungen. Die Konstruktion muss weder jede Aufstellung erzeugen noch ihre Erreichbarkeit behaupten. Die Strategiekanten werden gesondert geprüft. `add` behält zunächst 374.224 Kombinationen aus schwarzer Aufstellung und weißer Figur im Gebiet. Der zweite Übertritt muss bereits sicher sein. Für den Fall eines weißen Abzugs muss ein schwarzer Zug nach `finalStage` existieren.

`preserve` prüft den Verbleib der Figur bei einem weißen Außenzug und sämtliche internen Züge. Sie umfassen Schläge, das Öffnen einer Linie durch den Abzug und alle vier Umwandlungen. Schwarz darf die verbliebene Figur schlagen, wenn anschließend `finalStage` gilt. Die so gesicherten Zielfelder stehen in `take`. Der Typ einer dort geschlagenen Figur ändert das Ergebnis des Rückschlags nicht. Für die übrigen Fälle muss ein stiller schwarzer Zug in eine weiterhin zugelassene Kombination führen.

`solve` entfernt Einträge, sobald eine nötige Antwort fehlt. Nach den Durchläufen verbleiben 206.880, 200.015, 199.297, 199.221 und schließlich **199.212** Einträge. Ein weiterer vollständiger Durchlauf entfernt keinen mehr. Ausschließlich dieser letzte Bestand wird für die Eröffnung benutzt. Jeder beliebig lange Spielverlauf, der in diesem Bestand bleibt, übersteht jeden einzelnen Zug. Das folgt durch Induktion über die Länge eines beliebigen endlichen Präfixes. Eine Schranke für die Zahl der Zwischenzüge ist dafür entbehrlich.

[Programm](two.cpp) · [Prüflauf](../logs/two.log) · [Unabhängige Zählung](../logs/count.log) · [Lokale Zugregeln](../../ChessBlackFive/search/fastlocal.hpp)
