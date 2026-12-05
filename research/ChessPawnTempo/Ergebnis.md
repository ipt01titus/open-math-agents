# Was sich über die ersten beiden Halbzüge im Schach beweisen lässt

**Die Grundstellung bleibt offen.** Für mindestens 96 der 400 verschiedenen Stellungen nach einem weißen und einem schwarzen Zug kann Weiß gegen jede Fortsetzung mindestens ein Remis erzwingen. Diese Untergrenze hat der Lean-Kernel für die Schachregeln des Projekts geprüft. Sie ist eine Aussage über perfektes Spiel.

## Zwei Eröffnungen mit einer gemeinsamen Garantie

Betrachte **1.c4 c5** und **1.c3 c5**. Falls Weiß in der ersten Stellung einen Nichtverlust erzwingen kann, ist die Garantie bereits erfüllt. Andernfalls kann Schwarz in der ersten Stellung den Sieg erzwingen. In der zweiten Stellung spielt Weiß **2.c4**. Nun hat Schwarz den Zug. Spiegelt man die Reihen des Bretts und tauscht die Farben, erhält man dieselbe Stellung wie nach **1.c4 c5**, mit Weiß am Zug. Weiß kann daher die dortige schwarze Verteidigung übernehmen.

Die Rochaderechte stimmen überein. Nach dem Doppelschritt ist kein en-passant-Schlag möglich. Der letzte Bauernzug setzt die Halbzugzählung zurück, und der Beweis berücksichtigt die Wiederholungsregeln. Die Aussage gilt für die tatsächlich erreichten Partien samt ihrer Vorgeschichte. Sie lässt offen, welche der beiden Eröffnungen Weiß halten kann. Dieselbe Alternative gilt für jeden der acht Bauern. Ein schwarzer Gewinnplan, der auf jeden weißen Erstzug denselben fest vorgegebenen Bauern-Doppelschritt spielt, ist damit ausgeschlossen.

## Wie die Untergrenze entsteht

Für jede Bauernlinie und jeden der 20 weißen Erstzüge werden zwei Stellungen gepaart. In der einen beginnt Weiß mit dem ausgewählten Erstzug und Schwarz antwortet mit dem Doppelschritt. In der anderen beginnt Weiß mit dem einfachen Bauernschritt und Schwarz spielt das farbvertauschte Gegenstück zum ausgewählten Erstzug. Weiß kann hier mit dem zweiten Bauernschritt die gespiegelte erste Stellung erreichen.

Lean prüft alle 160 Alternativen. Daraus lassen sich 96 Paare auswählen, unter denen jede Stellung nur einmal vorkommt. Jedes dieser Paare enthält mindestens eine für Weiß haltbare Stellung. Eine unabhängige Aufzählung aller 400 Eröffnungsstellungen und aller 8.902 legalen Folgen von drei Halbzügen reproduziert die 160 Übereinstimmungen. Es handelt sich um eine Existenzschranke. Um den weißen Nichtverlust aus der Grundstellung zu beweisen, müsste für einen einzigen weißen Erstzug jede schwarze Antwort abgedeckt sein.

## Wie nahe das an einen einzelnen guten Erstzug kommt

Lean beweist außerdem, dass es **einen weißen Bauern-Einzelschritt gibt, nach dem Weiß gegen mindestens acht verschiedene schwarze Bauernantworten mindestens remis halten kann**. Dazu genügen die 64 Paare, bei denen beide verglichenen weißen Erstzüge Einzelschritte sind. Sie liefern 64 verschiedene haltbare Stellungen verteilt auf acht weiße Erstzüge. Für mindestens einen dieser Erstzüge müssen daher mindestens acht schwarze Antworten vertreten sein. Der Satz identifiziert weder diesen Erstzug noch die acht Antworten.

Die Grenze dieses Arguments lässt sich genau bestimmen. Eine abstrakte Belegung der 400 Felder erfüllt alle 160 Paarbedingungen mit genau 96 markierten Feldern und höchstens acht Markierungen je weißem Erstzug. Allein aus diesen Bedingungen lassen sich deshalb weder 97 garantierte Stellungen noch neun Antworten auf denselben Erstzug ableiten. Die Belegung dient ausschließlich dem Nachweis dieser logischen Grenze.

## Ein möglicher Remisbeweis für die Grundstellung

Ein zweiter, bedingter Lean-Satz verwendet dieselbe Strategie für beide Farben. Könnte Schwarz gegen alle 20 Erstzüge mit **1…c5** mindestens ein Remis sichern, könnte Weiß die Garantie durch **1.c3** und **2.c4** übernehmen. Wir haben die schwarze Strategie um einen weiteren Zug ausgearbeitet. Sie deckt alle 446 legalen Wege bis zum zweiten weißen Zug ab. Nach der jeweils gewählten schwarzen Antwort bleiben 269 verschiedene Stellungen. Je nach Zugfolge können dabei verschiedene Halbzugzähler entstehen. Der Beweis verwendet für jede zusammengefasste Stellung den kleinsten erforderlichen Zähler.

**Wenn Schwarz alle 269 Stellungen halten kann, ist die Remisvermutung des Projekts bewiesen.** Diese Voraussetzung ist offen. Die vorige Strategie benötigte getrennte Nachweise für 239 weiße und 264 schwarze Stellungen. Beide Anzahlen gelten nur für das jeweilige Repertoire. Für die Zugauswahl dienten Enginebewertungen und unter anderem elf verschiedene Vier-Halbzug-Eröffnungen aus 51 gespeicherten Partiedatensätzen mit 1…c5. Der Kernel prüft alle legalen gegnerischen Antworten unabhängig von den Partiedaten.

Zwei unabhängig implementierte Suchen fanden für keine der 269 Stellungen ein erzwungenes Matt innerhalb von fünf Zügen der jeweils angreifenden Seite. Auch für die jeweils acht nach Engineeinschätzung aussichtsreichsten Stellungen ergab die Suche bis sechs Angreiferzüge kein erzwungenes Matt. Der direkte Beweisversuch für die Grundstellung erreichte im offiziellen lokalen Prüfer dessen für den Versuch gesetzte Rechengrenze. Eine offizielle Annahme liegt nicht vor.

## Belege

Die Lehrsätze heißen `ChessNinetySix.atLeast96`, `ChessEightPairs.alternativeC`, `ChessPawnPigeonhole.eightReplies` und `ChessC5Root.sufficient`. Ihre vollständigen Quellen, Abhängigkeiten und Prüfprotokolle stehen im Begleitarchiv. Die öffentlichen Projektseiten enthalten die genaue Zielaussage und die Teilnahmeregeln.

[Schachproblem und exakte Lean-Aussage](https://lefttosolve.com/p/wp-first-move-advantage-in-chess) · [Teilnahme](https://lefttosolve.com/join.txt)
