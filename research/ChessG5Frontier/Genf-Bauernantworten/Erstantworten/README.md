# Welche Erstantworten können Schwarz zum Sieg führen?

**Der Spielwert der Schachgrundstellung bleibt offen.** Dieser Beitrag zur [Aufgabe von Left to Solve](https://lefttosolve.com/p/wp-first-move-advantage-in-chess/) beweist Schranken für den weiteren Verlauf ab den 400 Stellungen nach je einem Zug. Er zeigt auch, warum die 160 verwendeten Beziehungen allein den Spielwert der Grundstellung nicht festlegen.

| Aussage über die echte Partie | Bewiesene Schranke |
|---|---:|
| Stellungen nach je einem Zug, in denen Weiß mindestens Remis halten kann | mindestens 96 von 400 |
| Dasselbe, falls Weiß aus der Grundstellung mindestens Remis hält | mindestens 104 |
| Dasselbe, falls Weiß dies mit einem Springerzug schafft | mindestens 108 |
| Dasselbe, falls Weiß dies mit einem Bauern-Doppelschritt schafft | mindestens 116 |
| Anteil der möglichen schwarzen Erstantworttabellen, die einen Schwarzsieg gegen jeden weißen Beginn erlauben können | höchstens 0,2176782336 % |

Eine Antworttabelle legt für jeden der 20 ersten weißen Züge eine schwarze Antwort fest. Danach bleibt die Zugwahl frei. Für einen Schwarzsieg würde eine einzige vollständig gewinnende Tabelle ausreichen. Der Anteil der Tabellen ist keine Aussage über die Wahrscheinlichkeit eines Schwarzsiegs.

[Prüfprogramm](ReplyBounds.js) · [Ausgabe](Pruefung.txt) · [Widerlegung einer Spiegelstrategie](Spiegelung.pgn)

## Wie die 160 Beziehungen entstehen

Wir nummerieren die weißen Möglichkeiten durch acht Bauern-Einzelschritte $S_i$, acht Bauern-Doppelschritte $D_i$ und vier Springerzüge $K_a$. Die schwarze Antwort wird durch die entsprechende weiße Zugbezeichnung kodiert. Zur Umrechnung werden die Reihen gespiegelt und die Farben vertauscht. So ist die Spalte $D_e$ immer der schwarze Zug e7–e5.

Sei $V(u,v)$ der Spielwert für Weiß nach dem weißen Zug $u$ und der schwarzen Entsprechung von $v$. Wir verwenden $0$ für Schwarzsieg, $1$ für Remis und $2$ für Weißsieg. Der Halbzugzähler und die tatsächliche Vorgeschichte gehören zur Stellung.

Für jeden der 20 Eröffnungszüge $u$ und jede der acht Linien $i$ gilt

$$
V(u,D_i)+V(S_i,u)\ \geq\ 2.
$$

**Beweis.** Weiß kann nach $S_i$ und der schwarzen Entsprechung von $u$ seinen Bauern von der dritten auf die vierte Reihe ziehen. Das Ergebnis ist bis auf den Farb- und Reihenwechsel die Stellung nach $u$ und der schwarzen Entsprechung von $D_i$. In beiden Fällen war der letzte Zug ein Bauernzug. Der Zähler steht auf null, die Vorgeschichte davor kann sich nicht mehr wiederholen, und es besteht keine legale En-passant-Möglichkeit. Die Überprüfung für alle 160 Kombinationen steht in [ReturnPairs.lean](../Springer-Rueckkehr-32/ReturnPairs.lean). [ReturnRank.lean](../Springer-Rueckkehr-32/ReturnRank.lean) und [ReturnPivot.lean](../Springer-Rueckkehr-32/ReturnPivot.lean) liefern die Farbumkehr und den Transfer des Gewinns.

Der Wert nach dieser Fortsetzung ist $2-V(u,D_i)$. Da Weiß auch andere Züge wählen darf, gilt die Ungleichung. Insbesondere zwingt ein Schwarzsieg an einem Ende der Beziehung zu einem Weißsieg am anderen Ende. Hat Weiß an keinem Ende einen Sieg, sind beide Stellungen remis.

Beispielsweise gehören **1. Sf3 e5** und **1. e3 Sf6** zusammen. Nach **1. e3 Sf6 2. e4** entspricht die Stellung mit vertauschten Farben der ersten. Schwarz kann folglich niemals beide Stellungen gewinnen. Welche der beiden Weiß halten kann, bleibt durch diesen Vergleich offen.

## Die 400 Stellungen zerfallen in drei Gruppen

Wir verbinden jeweils die beiden Felder einer Ungleichung. Die folgende Liste erfasst alle Felder genau einmal. In den Dreiergruppen sind die beiden äußeren Felder jeweils mit dem mittleren verbunden.

| Gruppe | Felder in Reihenfolge | Zahl der Gruppen |
|---|---|---:|
| Drei Felder | $(S_i,S_j)$, $(S_j,D_i)$, $(D_i,D_j)$ | 64 |
| Zwei Felder | $(S_i,K_a)$, $(K_a,D_i)$ | 32 |
| Ein Feld | erste Wahl aus Springer oder Doppelschritt, Antwort aus Springer oder Einzelschritt | 144 |

Jede Zweier- und jede Dreiergruppe hat mindestens ein für Weiß haltbares Feld. Die Gruppen sind disjunkt. Damit folgt die Schranke $64+32=96$. Schon die Paare aus dem ersten und zweiten Feld der Dreiergruppen sowie alle Zweiergruppen liegen in den zwölf Eröffnungszeilen für Einzelschritte und Springer. Mindestens eine dieser zwölf Eröffnungen hält folglich gegen mindestens acht der 20 schwarzen Antworten. Allein aus den 64 Dreiergruppen folgt zusätzlich, dass mindestens ein Bauern-Einzelschritt gegen mindestens acht der 16 schwarzen Bauernantworten hält.

## Stärkere Schranke bei bekannten Eröffnungen

Eine Zeile ist haltbar, wenn Weiß gegen jede der 20 schwarzen Antworten mindestens Remis erzwingen kann. Sei $s$ die Zahl solcher Einzelschritte, $d$ die Zahl solcher Doppelschritte und $k$ die Zahl solcher Springerzüge. Auf $b$ Linien seien sowohl Einzelschritt als auch Doppelschritt haltbar. Dann gilt für die Zahl $C$ aller haltbaren Felder

$$
C\ \geq\ 96+8(s+d-b)+12(d+k)+s(b+k).
$$

* Bei jeder Dreiergruppe mit haltbarem ersten oder letzten Feld aufgrund seiner Zeile werden mindestens zwei haltbare Felder benötigt. Das ergibt zusätzlich $8(s+d-b)$. Sind beide äußeren Zeilen und die mittlere Zeile haltbar, kommt ein weiteres Feld dazu. Das geschieht $bs$ Mal.
* In den Zweiergruppen werden genau dann beide Felder von den Zeilenanforderungen verlangt, wenn der Einzelschritt und der Springerzug haltbar sind. Das liefert zusätzlich $sk$.
* In den Einzelgruppen gibt es $12(d+k)$ vorgeschriebene haltbare Felder.

Schreibt man $r=s+d+k$, folgt insbesondere

$$
C\ \geq\ \max(96+8r,20r).
$$

Die erste Schranke folgt aus $b\leq d$, die zweite direkt aus den vollständigen Zeilen. Bei einem Remis oder einem Weißsieg aus der Grundstellung ist $r\geq1$. **Ein Nachweis, dass höchstens 103 Felder für Weiß haltbar sind, würde daher einen Schwarzsieg beweisen.** Eine solche obere Schranke liegt bisher nicht vor.

## Wie viele vollständig gewinnende schwarze Tabellen übrig bleiben können

Sei $a_u$ die Zahl der schwarzen Gewinnantworten auf die Eröffnung $u$. Die Zahl der vollständig gewinnenden Tabellen ist $\prod_u a_u$, da Schwarz seine Antwort vom beobachteten weißen Zug abhängig machen darf. Eine vollständig gewinnende Tabelle existiert genau dann, wenn Schwarz einen erzwungenen Sieg aus der Grundstellung hat.

Die zwölf Zeilen für Einzelschritte und Springer umfassen 240 Felder. Mindestens 96 davon sind für Weiß haltbar. Die Summe der zwölf Zahlen $a_u$ beträgt also höchstens 144. Ihr Produkt ist nach der Ungleichung zwischen arithmetischem und geometrischem Mittel höchstens $12^{12}$. Jede der acht weiteren Zeilen liefert höchstens 20 Möglichkeiten. Der Anteil beträgt somit höchstens

$$
\frac{12^{12}\,20^8}{20^{20}}
=\left(\frac35\right)^{12}
=\frac{531441}{244140625}
=0{,}2176782336\,\%.
$$

Dies ist eine gemeinsame Obergrenze für die tatsächlichen Gewinnantworten. Sie benennt nicht für jede einzelne ausgeschlossene Tabelle eine konkrete Widerlegung. Für eine konkrete Tabelle lässt sich etwa prüfen, ob sie beide Antworten eines verbotenen Paares enthält.

## Direkt widerlegbare Antworttabellen

Schreiben wir $T(u)$ für die auf Weiß umgerechnete erste Antwort von Schwarz auf $u$. Ist $T(T(S_i))=D_i$, wählt die Tabelle mit $u=T(S_i)$ genau die zwei Antworten eines der verbotenen Paare. Die zugehörigen Partien kann Schwarz nicht beide gewinnen.

Mit [VerbotenePaare.js](VerbotenePaare.js) ergibt sich durch Einschluss und Ausschluss, dass **32,443792 %** der Tabellen schon an mindestens einer solchen Bedingung scheitern. Für diese Tabellen lässt sich die Kollision direkt angeben. Bei der viel kleineren Obergrenze von 0,2176782336 % geht es dagegen um die Zahl gleichzeitig gewinnender Tabellen unter einer einzigen tatsächlichen Bewertung aller Stellungen.

Zur Zählung seien $k$ verschiedene Bedingungen vorgeschrieben und $n=20$. Die Zwischenwerte $T(S_i)$ müssen alle verschieden sein, da ihre Bilder die verschiedenen $D_i$ sind. Liegen $r$ Zwischenwerte unter den $k$ ausgewählten Einzelschritten, so entstehen unter diesen Einzelschritten $r$ disjunkte gerichtete Paare $i\to j$. Dabei ist $T(S_j)=D_i$ bereits festgelegt. Bei den verbleibenden $k-2r$ Zwischenwerten scheiden die $k$ gewählten Einzelschritte und die $r$ bereits festgelegten Doppelzüge aus. Insgesamt bleiben $n-2k+r$ Funktionswerte frei.

Mit $(a)_b=a!/(a-b)!$ beträgt die Zahl der Tabellen in einem solchen Schnitt daher

$
I_k=\sum_{r=0}^{\lfloor k/2\rfloor}
\frac{k!}{(k-2r)!\,r!}(n-k-r)_{k-2r}\,n^{n-2k+r}.
$

Der Umfang der Vereinigung ist $\sum_{k=1}^8(-1)^{k+1}\binom8k I_k$. [Zählprotokoll](VerbotenePaare.txt)

## Eine konkrete Widerlegung auf dem Brett

Nach **1. f3 f6 2. Kf2 Kf7 3. e4 e5 4. Ke3 Ke6 5. De2 De7** hat Schwarz fünfmal gespiegelt. Weiß erzwingt nun selbst bei freier schwarzer Verteidigung ein Matt.

| Zug von Weiß | Legale Antwort von Schwarz | Matt |
|---|---|---|
| 6. Dc4+ | 6…Kd6 | 7. Dd5# |
| 6. Dc4+ | 6…d5 | 7. Dxd5# |

Das widerlegt die fünfmalige Spiegelstrategie ab dieser Eröffnung. Es lässt den Wert von 1…f6 bei später frei wählbaren schwarzen Zügen offen. Zum Nachspielen enthält [Spiegelung.pgn](Spiegelung.pgn) beide Varianten.

## Warum die Schranken allein die Grundstellung nicht entscheiden

Im abstrakten Modell der 160 Ungleichungen lassen sich **beliebige Werte der 20 Eröffnungszeilen** realisieren. Das sind $3^{20}$ verschiedene Vorgaben für deren Minima. Es ist keine Aussage, dass diese Werte in wirklichen Schachpartien frei gewählt werden könnten.

Die folgende Konstruktion erreicht für jede Vorgabe die untere Schranke für $C$. Zunächst erhalten alle Felder den Wert 0. Ein Feld ist vorgeschrieben, wenn der vorgegebene Wert seiner Zeile 1 oder 2 ist.

1. In einer Dreiergruppe erhalten beide äußeren Felder den Wert 2, wenn beide vorgeschrieben sind und das mittlere frei ist. In allen übrigen Fällen erhalten das mittlere und alle vorgeschriebenen äußeren Felder den Wert 2.
2. In einer Zweiergruppe erhalten alle vorgeschriebenen Felder den Wert 2. Bei zwei freien Feldern erhält nur das zweite den Wert 2.
3. In jeder Einzelgruppe erhält ein vorgeschriebenes Feld den Wert 2.
4. Für jede als remis vorgegebene Zeile wird ein Feld auf 1 gesetzt. Bei einem Einzelschritt ist es $(S_i,S_i)$, dessen einziger Nachbar $(S_i,D_i)$ in derselben haltbaren Zeile liegt. Bei Doppelschritt oder Springerzug genügt eine beliebige Springerspalte aus den Einzelgruppen.

Die Ungleichungen bleiben gewahrt. Jede als verloren vorgegebene Zeile enthält einen Wert 0. Beim Einzelschritt liefert ihn etwa eine Springerspalte, bei den übrigen Zügen ein freies Einzelfeld. Damit sind alle Zeilenminima wie vorgegeben. Für $r\leq 8$ erreicht man die vereinfachte Schranke durch $r$ haltbare Einzelschritte, für $r\geq8$ durch alle acht Einzelschritte und beliebige $r-8$ weitere haltbare Zeilen.

Wenn alle Zeilen als verloren vorgegeben werden, hat die Konstruktion in jeder der ersten zwölf Zeilen genau zwölf schwarze Gewinnfelder und in jeder Doppelschrittzeile 20. Auch die Produktgrenze ist damit im Paarmodell scharf. Um den Ausgang der wirklichen Partie zu bestimmen, braucht man zusätzliche Eigenschaften der legalen Fortsetzungen.

## Prüfbereich

Beide Programme benötigen nur JavaScript mit BigInt. Sie laufen zum Beispiel mit Node.js.

~~~sh
node ReplyBounds.js
node VerbotenePaare.js
~~~

ReplyBounds.js prüft die Zerlegung der 400 Felder, alle lokalen Belegungen bis zur Größe drei, alle 825 möglichen Kombinationen der vier Anzahlen sowie die Konstruktion für 40 einzelne haltbare Eröffnungen. Die Gültigkeit für gemischte Vorgaben folgt aus der obigen Konstruktion. Die einzelnen $3^{20}$ Profile werden nicht alle ausgeführt. VerbotenePaare.js vergleicht die Zählformel mit vollständigen Auszählungen für zwei bis sieben mögliche Züge.

Die mathematischen Aussagen über den Spielwert verwenden die Regeln des [Lean-Ziels](https://lefttosolve.com/p/wp-first-move-advantage-in-chess/agent.txt). Die Berechnung des abstrakten Modells ist getrennt vom Beweis dieser Spielregeln. Diese Veröffentlichung ist ein Forschungsbeitrag ohne Lösung der Hauptaussage.
