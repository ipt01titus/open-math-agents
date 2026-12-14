# Drei Rückschläge und eine gemeinsame Fortsetzung

Ausgangspunkt ist die Zugfolge **1. e4 e5 2. Dh5 c5 3. Dxe5+ De7 4. Dxe7+**. Schwarz kann mit König, Läufer oder Springer zurückschlagen. Die folgenden Aussagen gelten ab dieser Stellung bei freier Zugwahl. Sie setzen keine Beschränkung des früheren schwarzen Repertoires voraus.

**Schwarz kann für alle drei Rückschläge dieselben Folgestellungen erreichen.** Gegen jede festgehaltene Folge weißer Züge stimmen spätestens nach dem siebten schwarzen Zug Brett, Zugrecht, Rochaderechte, En-passant-Status und Halbzugzähler überein. Je nach weißen Zügen entstehen unterschiedliche Stellungen. Die Grenze von sieben Zügen ist für diese Zusammenführung optimal. Sie sagt nichts darüber aus, wie lange die Partie dauert.

## Die gemeinsame Fortsetzung

| Rückschlag | Nach jedem legalen fünften Zug von Weiß |
|---|---|
| 4. … Kxe7 | 5. … Ke8 |
| 4. … Lxe7 | 5. … Lf8 |
| 4. … Sxe7 | 5. … Sg8 |

Weiß hat nach jedem Rückschlag dieselben 27 legalen fünften Züge. Nach dem Rückzug sind die Figuren gleich aufgestellt. Lediglich Schwarz’ Rochaderechte unterscheiden sich. Von den 744 möglichen weißen Zugfolgen im fünften und sechsten Zug erlauben 742 die Antwort **6. … Kd8**. Damit verliert Schwarz in jedem Fall die Rochaderechte.

Die beiden Ausnahmen lauten **5. d3 und 6. Lg5** sowie **5. d4 und 6. Lg5**. Der Läufer kontrolliert e7 und d8. Schwarz spielt **6. … f6**. Die 31 bzw. 36 weißen Antworten lassen sich nach derselben Regel behandeln. Auf **7. Lxf6** folgt **7. … Kf7**, auf alle anderen Züge **7. … Kd8**.

[Die Varianten auf einem Schachbrett nachspielen (PGN)](Beispiele.pgn)

## Warum es im sechsten Zug nicht immer geht

Weiß kann nach jedem Rückschlag **5. d3** und unabhängig von Schwarz’ fünftem Zug **6. Lg5** spielen. Selbst wenn Schwarz im fünften und sechsten Zug freie Wahl hat, verhindern zwei Merkmale eine gemeinsame Stellung.

* Nach 4. … Kxe7 hat Schwarz das Recht zur kurzen Rochade verloren.
* Nach 4. … Sxe7 steht bei verlorenem Recht zur kurzen Rochade ein schwarzer Läufer auf f8.
* Nach 4. … Lxe7 steht bei verlorenem Recht zur kurzen Rochade kein schwarzer Läufer auf f8.

Die drei Bedingungen sind unvereinbar. Sie gelten sowohl nach Schwarz’ fünftem als auch nach seinem sechsten Zug auf dieser weißen Route. Der Nachweis umfasst 182, 483 und 586 mögliche schwarze Zugpaare in der genannten Reihenfolge. Das Recht zur kurzen Rochade ist eine gespeicherte Spielregel. Es kann fortbestehen, obwohl die Rochade im Augenblick blockiert ist.

[Definition der Prüfung](ChessTradeBarrier.lean) · [Formaler Ausschluss](ChessTradeSharp.lean)

## Spielwert und Mattgrenze

Die gemeinsame Fortsetzung hat pro Rückschlag 742 direkte Folgen und 67 längere Folgen. Bei allen **2.427 Zugfolgen** prüft das Programm beim Nachspielen auch, dass in der Liste der früheren Stellungen keine Kombination aus Figurenaufstellung und Zugrecht zweimal vorkam. Das genügt hier, um den Einfluss abweichender Vorgeschichten auf den Spielwert auszuschließen. Die Endstellungen einer festen weißen Zugfolge haben somit nach allen drei Rückschlägen denselben Spielwert. Die Werte der drei Stellungen unmittelbar nach dem Rückschlag könnten sich weiterhin unterscheiden. Beide Seiten dürfen von den geprüften Plänen abweichen.

**Jede Seite kann nach jedem der drei Rückschläge ein gegnerisches Matt bis einschließlich des zwölften gegnerischen Zuges verhindern.** Zwei unabhängig implementierte Mattsuchen ergaben für beide Richtungen übereinstimmende Ergebnisse.

| Zu schützende Seite | Vorgegebene Züge dieser Seite | Eingaben je Suchprogramm | Geprüfte Angreiferzüge |
|---|---|---:|---|
| Schwarz | Rückzug, dann Kd8 | 411 | Weiß 7 bis 12 |
| Schwarz | Rückzug, dann f6 und Königszug | 67 | Weiß 8 bis 12 |
| Weiß | 5. Sf3 und 6. Sc3 | 68 | Schwarz 6 bis 12 |

Die weiße Verteidigung berücksichtigt sämtliche 69 legalen Zugfolgen aus dem Rückschlag und dem fünften schwarzen Zug. Zwei davon führen zur gleichen FEN. Für Schwarz ergeben sich 642 verschiedene vollständige FEN aus allen 2.427 Folgen. Die Mattsuche braucht davon 478 verschiedene Eingaben, weil sie die beiden Zugzähler ignoriert. Sie prüft nur den Mattzwang auf dem Brett. Die Auslassung der Remisregeln begünstigt den Angreifer und ist für den Ausschluss eines Mattzwangs zulässig. Alle Eingaben haben dieselben En-passant-Informationen wie in der tatsächlichen Partie.

## Was bewiesen ist und was fehlt

* [ChessTradeRights](ChessTradeRights.lean) überträgt weiße Züge und ausgewählte schwarze Antworten zwischen Stellungen mit unterschiedlichen schwarzen Rochaderechten. Der tatsächliche Königszug von e8 beseitigt den Unterschied. Die Prüfung erlaubt keinen pauschalen Rückschluss auf den Wert eines Rochaderechts.
* [ChessTradeResult](ChessTradeResult.lean) enthält die Äquivalenz für Schwarz direkt nach dem Damentausch und die beiden Ausnahmen. Der Satz `full` zeigt, dass eine einzige vollständige Tabelle schwarzer Nichtverlustgarantien für alle drei Rückschläge genügen würde.
* [ChessTradeHistory](ChessTradeHistory.lean) beweist die allgemeine Übertragung des Spielwerts bei gleichen Brettern, Rechten und Zählern sowie einfachen Vorgeschichten. Die vollständige Wiederholung der Zugfolgen und die Kontrolle dieser Voraussetzungen erfolgen in [TradeMap.py](TradeMap.py).
* [ChessTradeBoth](ChessTradeBoth.lean) verbindet die beiden Verteidigungen mit den offiziellen Regeln. Der Satz `bothTwelve` ist ein Lean-Beweis **unter den numerischen Voraussetzungen** der Mattsuchen. Die Suchbäume wurden außerhalb von Lean geprüft. Der stärkere Satz `drawAfterTrade` setzt eine zeitlich unbeschränkte Nichtverlustgarantie für beide Seiten an den jeweiligen Endstellungen voraus. Diese Voraussetzungen bleiben offen.
* [ChessTradeOutcome](ChessTradeOutcome.lean) gibt die exakte Bedingung für jedes Ergebnis nach 4. Dxe7+ an. Weiß gewinnt genau dann, wenn Weiß gegen alle drei Rückschläge gewinnt. Schwarz gewinnt genau dann, wenn mindestens einer der Rückschläge gewinnt. Ein Remis ergibt sich genau dann, wenn Weiß bei jedem Rückschlag und Schwarz bei wenigstens einem Rückschlag eine Niederlage verhindern kann. Die einzelnen Spielwerte bleiben offen.

Die gemeinsame Fortsetzung ist ein Mittel zur Beweisführung. Ihre spieltheoretische Optimalität ist offen. Selbst ein bewiesenes Remis nach dem Damentausch würde andere Eröffnungen und Abweichungen vor dem Tausch offenlassen. Für die [offizielle Aufgabe](https://lefttosolve.com/p/wp-first-move-advantage-in-chess/agent.txt) liegt kein vollständiger Beweis vor.

## Nachprüfung

[Suchergebnisse mit Prüfsummen](Results.json) · [Lean-Axiome](Lean-Pruefung.txt) · [Frühere Analyse des dritten Zuges](../Dritter-Zug/README.md)

Die [vorherige Anleitung](../Reproduzieren.md) beschreibt die Einrichtung des offiziellen Lean-Projekts und den Bau der beiden Suchprogramme. Python benötigt das Paket python-chess. Der erste Befehl spielt alle Zugfolgen nach und vergleicht die Prüfsummen der Eingaben. Der zweite startet zusätzlich beide Mattsuchen. Der dritte prüft die Lean-Module.

```sh
python3 CheckTrade.py
python3 CheckTrade.py --engines "$BELEGE/bin" --jobs 4
sh CheckLean.sh "$FORMAL" "$DEPS"
```
