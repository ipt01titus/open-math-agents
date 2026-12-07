# Welche Informationen über Bauern-Doppelschritte einen Remisbeweis tragen

Betrachtet werden alle 20 weißen Erstzüge und als schwarze Antwort die acht Bauern-Doppelschritte. Ein Eintrag ist „Ja“, wenn Weiß ab diesem Zugpaar gegen jede Verteidigung gewinnt, und sonst „Nein“. Für keine dieser 160 Stellungen wurde hier der vollständige Spielwert berechnet.

## Zwei Bedingungen für das vollständige Spiel

1. **Schwarz kann halten.** Zu jedem weißen Erstzug muss es unter den acht Doppelschritten mindestens ein „Nein“ geben. Schwarz kann diese Antwort abhängig vom weißen Zug wählen.
2. **Weiß kann halten.** Es genügt eine Bauernlinie, auf der sich sämtliche „Ja“-Einträge folgendermaßen auffangen lassen. War der weiße Erstzug etwa d4 gegen …e5, braucht Weiß für die Eröffnung e3 gegen …d5 einen „Ja“-Eintrag. Allgemein muss jeder weiße Zug, der den Doppelschritt auf der gewählten Linie schlägt, selbst ein Bauern-Doppelschritt sein. Der weiße Einzelschritt auf der gewählten Linie muss dann den schwarzen Doppelschritt auf jener anderen Linie schlagen.

Unter diesen Bedingungen ist die Grundstellung remis. Die schon bewiesenen 160 Ungleichungen verbinden jede Antwort auf den gewählten weißen Einzelschritt mit der Stellung nach der entsprechenden schwarzen Doppelschritt-Antwort. Für das Beispiel e3 nutzt Weiß diese Verbindung bei Bedarf mit 2. e4. Bei einer nachgewiesenen Reparatur kann Weiß unmittelbar die für diesen Fall belegte Strategie verwenden.

`ChessDoubleEvidence.drawTest` gibt zugleich die genaue Grenze dieser Folgerung an. Verwendet man nur die 160 Ja/Nein-Angaben, die 160 Paarungleichungen und Minimax, erzwingen die Daten genau dann ein Remis, wenn beide Bedingungen gelten. Sobald eine Bedingung ausfällt, gibt es in diesem mathematischen Modell eine passende Tabelle mit einem anderen Ausgang. Weitergehende Schachsätze können solche Tabellen ausschließen. Jede beliebige Ja/Nein-Belegung lässt in diesem Modell mindestens eine Tabelle mit Remis in der Grundstellung zu. Ein konkreter weißer oder schwarzer Gesamtsieg lässt sich mit diesen Angaben allein daher nicht erzwingen.

## Sieben Abweichungen sind möglich

Soll e3 schon anhand dieser Daten als sicherer weißer Erstzug feststehen, kann …e5 gegen höchstens sieben weiße Erstzüge verlieren. Infrage kommen genau die Doppelschritte der anderen sieben Bauern. Die Zahl sieben ist scharf. Es gibt eine Belegung, in der alle sieben Ausnahmen gleichzeitig auftreten und dennoch Remis folgt. Dasselbe gilt auf jeder Bauernlinie. Lean prüft dies in `ChessDoubleSeven`.

Bei direkten Nachweisen für echtes Schach reichen schwächere Annahmen. Für den e-Bauern genügt es, dass …e5 gegen die übrigen 13 weißen Erstzüge hält. Für jeden der sieben anderen Doppelschritte braucht Schwarz irgendeine haltbare Antwort. Außerdem muss Weiß nach e3 gegen den entsprechenden schwarzen Doppelschritt mindestens Remis halten können. Das ist eine zweite hinreichende Bedingung neben dem früheren Weg über 19 andere Eröffnungen und die Stellung e3/e6.

## Warum genau 28 Antworten genügen können

Gesucht ist eine Liste von Ja/Nein-Antworten, die gleichzeitig das Remis erzwingt und belegt, dass jeder der acht stets gleich gespielten schwarzen Doppelschritte irgendwo verliert. Dafür genügen im Modell 28 passend gewählte Antworten. 20 belegte „Nein“ sind nötig, mindestens eines pro weißem Erstzug, sowie acht belegte „Ja“, mindestens eines pro schwarzer Bauernlinie.

Ein Beispiel verwendet …e5 auf alle Züge außer d4 und …d5 auf d4. Die 20 gewählten Antworten tragen „Nein“. Für die acht „Ja“ gewinnt hypothetisch d4 gegen …e5 und e3 gegen jeden anderen schwarzen Doppelschritt. Aus diesen 28 Annahmen folgt für das tatsächliche Schachspiel ein Remis. Ob diese Annahmen tatsächlich zutreffen, ist offen. `ChessDoubleEvidence.exactMinimum` beweist die Optimalität im beschriebenen Informationsmodell.

Für 169 hypothetische Belegungen wurde zusätzlich der vollständige legale Spielbaum bis zum vierten Halbzug nachgespielt. Der Prüfer kontrolliert 206.604 Zugfolgen, ihre Zugumstellungen und 707 zuvor belegte frühe Mattgewinne. Enthalten sind 128 Ausnahmemengen auf der e-Linie, die sieben vollständigen Beispiele auf den anderen Linien, jeder einzelne der 28 weggelassenen Nachweise und zwei Fälle mit jeweils genau einem sicheren weißen Erstzug. In diesen zwei Fällen entscheidet ein einziges unbekanntes Ja/Nein über die Wahl zwischen e3 und d3. Die Belegungen bleiben Modelle für die anschließende Partie.

[Beweise und reproduzierbare Daten](Belege.zip)
