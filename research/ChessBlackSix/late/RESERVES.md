# Erste weiße Landung ab Zug 6

Schwarz spielt vor der ersten Landung die Folge Sc6, d6, Le6, Sf6, Dd7 und pendelt danach mit dem Turm zwischen a8 und c8. Für beide Turmstellungen prüft `reserves.cpp` je 26 Paare aus Figur und Schlagziel sowie die fünf stillen Eintritte Se5, Sg5, Sh6, Lh5 und Dh5.

* In 59 der 62 Fälle reicht eine gemeinsame Verteidigung im jeweiligen Fall bis einschließlich der fünften Landung ohne jede Schlagbedingung.
* Bei Txe6 in beiden Turmstellungen und Sxe6 mit Turm auf c8 reicht die geprüfte Strategie bis zur vierten Landung in jedem Fall. Sie reicht auch bis zur fünften, falls höchstens drei der ersten vier Landungen schlagen. Die fünfte selbst darf schlagen.
* Zusammen mit den bereits gesicherten 53 von 58 stillen Eintritten in beiden Turmstellungen sind damit 165 der 168 Paare einschließlich Turmstellung ohne Schlagbedingung abgedeckt. Die drei übrigen erfüllen die genannte bedingte Garantie. Diese Aufstellung betrifft ausschließlich späte erste Landungen.

Nach Dxb7 oder Txb7 folgt in beiden Stellungen Td8. Bei unveränderter weißer Belegung im Prüfgebiet wechselt der Turm zwischen d8 und c8. Sobald Weiß im Prüfgebiet zieht, es verlässt oder eine weitere Figur hineinzieht, wählt Schwarz eine der eigens geprüften Antworten. Nach Se5 kann Schwarz mit dem Springer von c6 schlagen, nach Sh6 mit dem Bauern von g7. Gegen Sg5 spielt der Turm von a8 nach b8 beziehungsweise von c8 nach a8.

## Nachrechnung

Aus diesem Verzeichnis mit den Headern des benachbarten Projekts ausführen. Die weitere Eingrenzung der drei Ausnahmen steht in der [Übersicht](../README.md).

```bash
g++ -std=c++17 -O3 -I../../ChessBlackFive/search reserves.cpp -o /tmp/reserves
/tmp/reserves > /tmp/reserves.log
diff -u reserves.log /tmp/reserves.log
```

Der Lauf ist ein externer computergestützter Beweis. Die Zugerzeugung und diese Suchlogik sind nicht in Lean formalisiert. Das Protokoll verwendet englische Figurenbuchstaben. Intern hat a8 die Nummer 0.

## Begründung der lokalen Suche

1. **Gebiet und Material.** Das Gebiet beginnt als schwarze Bretthälfte und umfasst stets alle schwarzen Figuren. Jede weiße Figur im Gebiet ist mit Typ und Feld bekannt. Für außerhalb mögliche weiße Figuren hält `s` obere Schranken fest. Die Gewichte sind 1 für Springer, 4 für Türme, 16 und 32 für die beiden Läuferfarben sowie 64 für die Dame. Anfangs sind das zwei Springer, zwei Türme, je ein Läufer pro Feldfarbe und eine Dame. Bauern und Könige werden außerhalb unbeschränkt zugelassen. Beim Eintritt wird der passende Vorrat vermindert. Beim Abzug oder beim Ausschließen des belegten Feldes wird er wieder erhöht, beim Schlagen durch Schwarz bleibt er vermindert. Läufer wechseln ihre Feldfarbe nie.
2. **Umwandlung.** Der erste hier geprüfte Eintritt erfolgt stets mit Springer, Läufer, Turm oder Dame. Ein weißer Bauer benötigt die vier weiteren Landungen auf den Reihen 5, 6, 7 und 8 zur Umwandlung. Sie ist frühestens auf der fünften Landung möglich. Jeder Eintritt mit Umwandlung prüft sofort alle vier Umwandlungstypen auf Mattfreiheit, selbst wenn lokal noch mehr Budget übrig ist. Eine Umwandlung außerhalb des Gebiets ist bis dahin unmöglich. Keine geprüfte erste Landung endet auf Reihe 8. Ein dort zuvor ausgeschlossenes Feld hätte vor der Umwandlung bereits eine zusätzliche Landung einer anderen Figur erfordert. Zusammen mit der ersten Landung und den vier Bauernzügen wären es mindestens sechs. Zusätzlich behandelt `safe` jedes ausgeschlossene Feld auf Reihe 8 so, als könne es unabhängig von den Vorräten jeden Figurentyp enthalten.
3. **Sicherheit.** `safe` prüft die bekannten Angreifer und jede mit den Vorräten mögliche Außenwirkung. Dazu genügen für Gleitfiguren die unversperrten Strahlen bis zum ersten Feld außerhalb. Benachbarte Außenfelder werden stets ausgeschlossen, was Bauern- und Königsschachs abdeckt. Alle schwarzen Wege liegen im Gebiet. `lives` verlangt am letzten betrachteten Zug Sicherheit oder eine konkrete wirksame Abwehr. Die Suche verwendet für Schwarz keine Rochade und keinen Doppelschritt. Ein weißer En-passant-Schlag ist daher ausgeschlossen. Eine weiße Rochade verändert keine Belegung im Gebiet.
4. **Alle weißen Züge.** `phase` prüft interne Züge, Abzüge und neue Eintritte. Für den letzten neuen Eintritt genügen Ziele mit direkter Angriffsmöglichkeit. Das hinzugekommene Hindernis kann keine Linie öffnen, und alle möglichen Linien aus dem Außenraum waren schon vorher geprüft. Interne Züge und Abzüge können ein Abzugsschach erzeugen und werden gesondert behandelt. Ein Abzug verbraucht kein Budget. Er darf ein Schach auslösen, sofern eine geprüfte schwarze Antwort folgt.
5. **Zwischenzüge und Terminierung.** `answer` verlangt einen wirklichen schwarzen Zug. `hold` deckt zusätzlich unveränderte lokale Belegung durch einen Schlag einer bekannten Figur oder einen umkehrbaren Wechsel zwischen zwei geprüften Phasen ab. Schwarz kann dieses Pendel beliebig oft wiederholen. In jeder rekursiven Fortsetzung sinkt entweder das Landungsbudget oder bei unverändertem Budget die Anzahl bekannter Eindringlinge. Das Vergessen eines Feldes dient nur als konservative Vereinfachung. Die Suche darf mögliche schwarze Antworten auslassen. Für jede weiße Möglichkeit muss eine erfolgreiche Antwort nachgewiesen sein.
6. **Zählen.** Jede lokal gezählte Landung ist eine wirkliche Landung. Beim Verkleinern des Gebiets können zusätzliche reale Landungen ungezählt bleiben. Für die drei markierten Fälle beginnt nach dem ersten Schlag das Restbudget bei vier mit `need=true`. Der erste lokal gezählte ruhige Eintritt entfernt diese Einschränkung. Ein vorgezogener Abschluss ist nur möglich, wenn bereits vier wirkliche Schläge gezählt wurden. Liegt dieser Abschluss auf der vierten tatsächlichen Landung, ist nur dann keine fünfte mehr geschuldet. Liegt er später, wurde das Ziel schon erreicht.
7. **Cache.** Ein Treffer verlangt exakte Gleichheit von schwarzer Belegung, Prüfgebiet und dem Code aus Material, bekannten weißen Figuren, Restbudget, Bedingung und Prüfart. Mit mehr als zwei weißen Figuren wird kein Eintrag verwendet. Hashkollisionen verdrängen lediglich Einträge.

Der Fall ohne jede erste Landung wird durch das geprüfte anfängliche Turmpendel gesichert. Remisregeln können die Partie früher beenden.
