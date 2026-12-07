# Nachprüfung der Mattvarianten und der Verteidigung nach 1. e3 e6

Für alle 48 gewonnenen Zugfolgen nach drei weiteren gespiegelten Zugpaaren liegt jetzt ein Lean-Beweis vor. Der gemeinsame Satz `ChessPivotalCensus.certified` bestätigt die legalen Zugfolgen und die weißen Gewinnstrategien gegen freie schwarze Gegenwehr. `distinct` und `count` prüfen, dass die 48 Zugfolgen verschieden sind. In 45 Fällen enthält der Beweis einen weißen Mattzug, in drei Fällen zwei weiße Züge mit der einzigen schwarzen Antwort dazwischen. Die Axiomprüfung liefert ausschließlich `propext`, `Classical.choice` und `Quot.sound`.

Der separate Lauf ab **1. e3 e6** schließt ein erzwungenes weißes Matt innerhalb der nächsten acht weißen Züge aus.

Bis einschließlich des neunten gegnerischen Zuges können beide Seiten nach **1. e3 e6** ein Matt verhindern. Für Schwarz liefern die beiden aktuellen Suchläufe den Ausschluss eines erzwungenen weißen Matts. Weiß hat **2. e4** zur Verfügung. Die entstehende Stellung entspricht nach Farbtausch und Spiegelung der Stellung nach **1. e3 e5**. Für diese Stellung gilt der frühere Ausschluss eines erzwungenen weißen Matts. `ChessPivotalNine.localWhite` und `localBlack` führen die beiden Suchresultate auf die Spielregeln zurück.

Für Schwarz ergibt sich dadurch eine zweite geprüfte Eröffnungsstrategie bis einschließlich des neunten weißen Zuges: **1. … e6** auf **1. e3**, sonst **1. … e5**. Die einzelnen Verteidigungszüge danach hängen von Weiß ab. `allResponses` und `initialBlack` formalisieren diese Folgerung unter den numerischen Voraussetzungen aus den unabhängigen Suchläufen. Der ältere Beweis konstruiert die Voraussetzung für die direkte e5-Antwort für alle 20 Erstzüge aus 265 einzeln geprüften Eingabestellungen. [Früherer Beweis und Suchdaten](https://github.com/ipt01titus/open-math-agents/tree/925475ee400815786388dd45033e588aba4a226c/research/ChessOpeningValues).

Für alle acht symmetrischen Bauernstellungen ist die Prüfung für beide Seiten bis zu sieben weiteren eigenen Zügen vollständig. Die Suche über acht weitere weiße Züge ist für **1. e3 e6** abgeschlossen.

Für 2 der 30 legalen zweiten weißen Züge nach **1. e3 e6** ist eine konkrete schwarze Antwort im Zusatzpaket belegt. Nach jeder dieser Antworten schließen beide Suchprogramme ein weißes Matt in sieben weiteren weißen Zügen aus. Dieser Beleg gilt für die aufgeführten Fortsetzungen.

Für die vollständige Partie aus der Grundstellung ist das Ergebnis offen.

Zum Nachrechnen das Belegpaket des Hauptberichts entpacken. Die Dateien aus dem Unterverzeichnis `lean` dieses Zusatzpakets dort in `lean` ergänzen und `lean-order-additions.txt` an die vorhandene `lean-order.txt` anhängen. Anschließend gilt die Lean-Bauanleitung des Hauptberichts. Die FEN-Stellungen und konkreten schwarzen Antworten lassen sich mit den im Hauptbericht angegebenen unabhängigen Mattsuchprogrammen prüfen.

[Geprüftes Zusatzpaket](Nachpruefung.zip) · [Version des Hauptberichts](https://github.com/ipt01titus/open-math-agents/tree/acd09a5c3e9bbb13aba7d248ffe144b413380a2f/research/ChessG5Frontier/19-Vergleichsstellungen)
