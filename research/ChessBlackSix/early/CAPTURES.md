# Erste Schläge auf den weißen Zügen 3 bis 5

[Die erste Prüfung](EARLY.md) lässt 61.476 Zugfolgen zu einem ersten Schlag auf einem anderen Feld als d6 oder h7 aus. `captures.cpp` behandelt alle diese Fälle. Das Ergebnis gilt bis einschließlich der fünften weißen Landung. Für einen ersten Schlag mit dem Turm auf e6 verlangt der Nachweis höchstens drei Schläge unter den ersten vier Landungen. Die fünfte Landung selbst darf immer schlagen. Für alle übrigen hier geprüften Fälle ist die Zahl der Schläge beliebig.

| Weißer Zug | Hier geprüfte erste Schläge | Darunter Txe6 | Ohne Einschränkung |
|---|---:|---:|---:|
| 3 | 23 | 0 | 23 |
| 4 | 1.450 | 2 | 1.448 |
| 5 | 60.003 | 119 | 59.884 |
| Gesamt | 61.476 | 121 | 61.355 |

Damit gilt für alle ersten Landungen bis zum fünften weißen Zug, einschließlich der früheren Bauernfälle und der Fälle auf dem zweiten Zug, die Garantie bei höchstens drei Schlägen unter den ersten vier Landungen. Unter den insgesamt 983.923 Zugfolgen bis zur ersten Landung in diesen fünf Zügen bleiben für eine unbeschränkte Garantie nur 121 Anfänge mit Txe6. Die Zahlen sind keine Wahrscheinlichkeiten.

## Verfahren

Vor der ersten Landung antwortet Schwarz der Reihe nach mit Sc6, d6, Le6 und Sf6, soweit die Stellung bereits so weit entwickelt ist. Der Prüfer testet jede vorgeschriebene Antwort am konkreten Brett. Nach der ersten Landung wählt er die folgenden Antworten, bis Weiß erneut landet oder eine lokal gesicherte Stellung erreicht wird. Die Zahlen sind die Zielindizes im gespiegelten Brett.

| Feld | Index | Antwort |
|---|---:|---|
| c8 | 2 | Dxc8, Sf6 und nach einem weißen Läuferschlag De6, nach einem Damenschlag Dd7 |
| a7 | 8 | Txa7 |
| b7 | 9 | Auf Zug 3 Lxb7 und Lc8, auf Zug 4 oder 5 Tc8 |
| e7 | 12 | Dxe7 und nach Sf6 die Dame von e7 nach d7 |
| f7 | 13 | Kxf7 und Ke8, nach einem weißen Turmschlag zusätzlich Se5 nach Abschluss der Entwicklung |
| g7 | 14 | Lxg7 |
| c6 | 18 | bxc6 |
| e6 | 20 | fxe6 |
| f6 | 21 | gxf6 |

Soweit noch notwendig und möglich, folgen Le6, Sf6 und Dd7. Nach einem Schlag auf c6 oder e6 hat Dd7 Vorrang vor Sf6. In der Variante mit Tc8 auf einen Schlag auf b7 kann die weiße Figur auf b7 bleiben oder abziehen.

Solange eine zweite Landung ausbleibt, prüft das Programm sämtliche legalen weißen Züge bis zum Abschluss dieser Zugfolge. `Reserves::White::hold` deckt dann vier weitere Landungen mit beliebig vielen Zwischenzügen ab. Bei einer sofortigen Rücknahme wird die geschlagene weiße Figur aus dem verfügbaren Material entfernt. Nach Tc8 berücksichtigt der Prüfer die Figur auf b7, sofern sie dort noch steht. Zieht sie ab, steht wieder das ganze Material für externe Angriffe zur Verfügung.

Bei einer früheren zweiten Landung genügt ein legaler schwarzer Zug, der Schutz vor drei weiteren Landungen gewährleistet. `localSecond` versucht dafür eine direkte Antwort mit den weißen Materialreserven. Die konkrete Suche aus dem ersten Prüfer kann zusätzlich in `lateLocal` die exakten verbliebenen weißen Figuren innerhalb und außerhalb der schwarzen Hälfte verwenden. Vor der fünften Landung ist nach einer ersten Landung durch eine andere Figur als einen Bauern keine weiße Umwandlung möglich. Für Lxc6 als zweite Landung nach einem ersten Schlag auf c6 sind bis zu fünf weitere weiße Züge bis zum lokalen Nachweis zugelassen, sonst vier. Ein Tiefenlimit ohne erfolgreichen Nachweis genügt nie.

Nur nach einem ersten Txe6 wird der Parameter `need` gesetzt. Er bleibt bestehen, solange alle bisherigen Landungen Schläge waren. Im lokalen Verfahren darf die fünfte Landung nur dann entfallen, wenn auch auf allen weiteren bis zur vierten gezählten Landungen geschlagen wird. Bei der Übergabe nach der zweiten Landung prüft die Suche ausdrücklich, ob auch diese ein Schlag ist. Ein lokaler Schlag ist stets ein echter Schlag. Ein beim Verkleinern des Gebiets nicht gezählter Zug kann diesen Nachweis nur strenger machen.

Die Speicher für erfolgreiche Antworten vergleichen die vollständige Stellung oder die schwarze Aufstellung, das aktuelle Gebiet, die erfassten weißen Figuren, die Materialreserven und den Restauftrag. Nach genau einer Landung und vor einem schwarzen Zug genügt die volle Stellung im gleichen Programmlauf, weil das Ziel des ersten Schlags feststeht und die erste zurückgeschlagene Figur aus dem fehlenden Material ersichtlich ist. Bereits erfolgreich geprüfte Antworten können daher unabhängig von der für die weitere Suche vorgesehenen Zugreihenfolge wiederverwendet werden.

## Nachprüfung

Mit GNU C++17, Bash, Python 3 und `chess==1.11.2` aufrufen. Das Argument ist der Ordner mit `reserves.hpp`. Die Verfeinerung für e6 steht in der [Übersicht](../README.md).

```bash
bash replay_captures.sh ../late
```

Der Lauf prüft 19 Gruppen aus weißer Zugnummer und Zielfeld und gleicht sie mit `captures.log` ab. Der Wert `piece -1` bedeutet, dass alle legalen weißen Figurentypen auf dem angegebenen Feld berücksichtigt werden. Die unabhängige Zählung mit python-chess in `count_captures.py` prüft die Vollständigkeit relativ zu den Restfällen aus `count_early.py`. Die Aussage ist ein rechnerischer Schachnachweis. Die konkrete Suche ist nicht in Lean formalisiert.

