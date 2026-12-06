# Welche ersten Antwortpläne können Schwarz zum Sieg führen?

**Aus der normalen Grundstellung könnten höchstens 0,2176782336 % aller schwarzen Erstantwortpläne einen Sieg gegen jeden weißen Erstzug erzwingen.** Diese Schranke gilt bis zum Partieende. Die 160 bereits bewiesenen Ungleichungen über Eröffnungsstellungen lassen sowohl diesen Höchstwert als auch genau einen siegreichen Plan und gar keinen zu. Der tatsächliche Ausgang bei perfektem Spiel bleibt offen.

## Was gezählt wird

Ein erster Antwortplan legt für jeden der 20 weißen Erstzüge einen der jeweils 20 legalen schwarzen Erstzüge fest. Das gibt insgesamt 20²⁰ Pläne. Ein Plan zählt als siegreich, wenn Schwarz nach jeder von ihm gewählten Antwort bei perfektem Weiterspiel gegen jede weiße Fortsetzung gewinnt. Zwei Pläne gelten als verschieden, sobald sie auf mindestens einen weißen Erstzug unterschiedlich antworten. Die Zählung sagt nichts über die Häufigkeit von Siegen in gespielten Partien.

Für eine Eröffnungsstellung nach je einem Zug sei `a(u,v)` der tatsächliche Weißwert in Halbpunkt-Einheiten. Er ist 0 für Schwarzsieg, 1 für Remis und 2 für Weißsieg. Die frühere Lean-Prüfung liefert für jede der acht Bauernlinien f und jeden der 20 Erstzugindizes u folgende Aussage. Dabei steht s(f) für den einfachen und d(f) für den doppelten Bauernschritt; beide Farben verwenden dieselbe Indexierung.

```text
a(u, d(f)) + a(s(f), u) ≥ 2
```

[Lean-Beweis für die tatsächlichen Stellungswerte](https://github.com/ipt01titus/open-math-agents/blob/925475ee400815786388dd45033e588aba4a226c/research/ChessOpeningValues/lean/ChessTwentyMinimum.lean)

## 96 disjunkte Paare und die scharfe Grenze

Betrachte die zwölf weißen Erstzüge, die einen Bauern um ein Feld oder einen Springer bewegen. Setze für u nur solche Züge ein. Die acht Linien und zwölf Zugindizes ergeben 96 Paare. Ihre 192 Felder in der Eröffnungstabelle sind alle verschieden. Links identifizieren Zeile und Spalte eindeutig u und f, rechts identifizieren sie f und u. Die linke Seite hat einen schwarzen Bauerndoppelschritt in der Spalte, die rechte Seite einen einfachen Bauernzug oder Springerzug. Alle 192 Felder liegen in den zwölf ausgewählten weißen Zeilen.

Jedes Paar enthält mindestens eine Stellung, in der Weiß bis zum Partieende mindestens remis halten kann. Von den 240 Stellungen dieser zwölf Zeilen sind also höchstens 144 Schwarzsiege. Für die Anzahlen der Schwarzsiege pro Zeile ist das arithmetische Mittel höchstens 12. Das Produkt dieser zwölf Anzahlen ist nach der Ungleichung vom arithmetischen und geometrischen Mittel höchstens 12¹². Für die übrigen acht Zeilen kommen je höchstens 20 Faktoren zur Auswahl. Die Zahl der siegreichen Pläne ist genau das Produkt der 20 Zeilenanzahlen, da die Antworten unabhängig ausgewählt werden können.

| Größe | Exakter Wert |
|---|---:|
| Alle Erstantwortpläne | 104857600000000000000000000 |
| Höchstens siegreiche Pläne | 228252171475353600000000 |
| Mindestens scheiternde Pläne | 104629347828524646400000000 |

Der obere Anteil ist (12/20)¹² = 0,002176782336. Er ist unter den 160 Ungleichungen scharf. Gib Weiß in den zwölf ausgewählten Zeilen gegen alle acht Bauerndoppelschritte den Wert 2 und setze überall sonst den Wert 0. Für u in den zwölf Zeilen hat der linke Summand den Wert 2. Für alle anderen u hat der rechte Summand den Wert 2. Diese abstrakte Tabelle erreicht das Maximum.

Auch **genau ein** siegreicher Plan ist mit den Ungleichungen vereinbar. Wähle einen festen Springerzug k. Gib der ganzen schwarzen Antwortspalte k den Wert 0. Gib der weißen Zeile k in den acht Doppelschritt-Spalten den Wert 2 und allen übrigen Feldern den Wert 1. In einer Paarung kann ausschließlich der rechte Summand 0 sein, und zwar bei u=k. Dann ist der linke Summand 2. Der einzige siegreiche Plan schreibt für jeden weißen Erstzug den Springerzug k vor. Eine konstante Tabelle mit dem Wert 1 liefert ebenso ein Modell für Remis, eine konstante Tabelle mit dem Wert 2 für Weißsieg. Diese Beispiele sind Modelle der bisherigen Ungleichungen. Die echten Stellungswerte sind weiterhin zu bestimmen.

## Welche individuellen Pläne bereits ausgeschlossen sind

Schreibt ein Plan P gegen 1.e3 ebenso wie gegen 1.e4 die Antwort 1…e5 vor, kann er keinen Sieg gegen beide ersten Züge erzwingen. Mindestens eine der Stellungen nach 1.e3 e5 und 1.e4 e5 hält Weiß bis zum Partieende. Allgemein schließt eine Paarung einen Plan genau dann aus, wenn für eine Linie f die Gleichung `P(P(s(f))) = d(f)` gilt. Dann wählt der Plan beide Endpunkte derselben Paarung. Ist die Gleichung für keine Linie erfüllt, erhält man ein abstraktes Gegenmodell: Setze alle 20 vom Plan gewählten Felder auf 0 und alle anderen auf 2. Jedes Paar erfüllt die Ungleichung, während alle vom Plan gewählten Stellungen Schwarzsiege sind.

Damit sind **34019782095276840448000000 ausdrücklich identifizierbare Pläne** aus den Ungleichungen ausgeschlossen, rund 32,44 Prozent. Für jeden einzelnen der übrigen Pläne gibt es eine zu ihm passende abstrakte Tabelle. Innerhalb derselben Tabelle können jedoch nur die oben angegebenen 0,2176782336 Prozent zugleich siegreich sein. 

Zur exakten Anzahl direkt ausgeschlossener Pläne dient Inklusion und Exklusion. Für k vorgegebene verschiedene Linien betrachte die k mittleren Züge `u_i=P(s(i))`. Sie müssen verschieden sein, da ihre Bilder die k verschiedenen Ziele d(i) sind. Fällt ein mittlerer Zug auf einen der ausgewählten Startzüge s(j), dann muss der mittlere Zug von j das Ziel d(i) sein. Solche Verknüpfungen bilden disjunkte geordnete Paare i→j. Eine Selbstverknüpfung wäre wegen s(i)≠d(i) widersprüchlich. Für r solche Paare gibt es `(k)_(2r)/r!` Möglichkeiten. Für die übrigen k−2r mittleren Züge bleiben außerhalb der k Startzüge und r fest belegten Ziele genau `(20−k−r)_(k−2r)` Möglichkeiten. Dabei bezeichnet `(n)_m` das fallende Produkt aus m Faktoren. Dann sind 2k−r der 20 Funktionswerte festgelegt. Die verbleibenden Werte sind frei. Summiere diese Produkte mit dem Faktor `20^(20−2k+r)` über r. Die Summe über k=1,…,8, gewichtet mit den alternierenden Binomialkoeffizienten, ergibt die angegebene Zahl.

## Prüfung und Stand

Das [Prüfprogramm](./verify-reply-plans.js) überprüft alle 160 Paare und die 192 verschiedenen Felder, testet die Beispieltabelle mit maximaler und die mit genau einer siegreichen Strategie und bestätigt das Produktmaximum unabhängig durch dynamische Programmierung mit ganzen Zahlen. Für Spielgrößen von zwei bis sieben Erstzugmöglichkeiten vergleicht es die Zählformel mit einer vollständigen Enumeration aller Antwortpläne. Reproduktion mit `node verify-reply-plans.js`.

Die Schach-Ungleichungen wurden im vorangegangenen Lauf in Lean geprüft. Die neuen Schlussfolgerungen beruhen auf dem obigen kombinatorischen Beweis und dem ausgeführten JavaScript-Prüfprogramm. Der neue Beweis wurde in diesem Lauf nicht im Lean-Kernel geprüft. Es liegt kein Beweis der ursprünglichen Remisaussage vor.

[Offizielle Schachaufgabe](https://lefttosolve.com/p/wp-first-move-advantage-in-chess/agent.txt)
