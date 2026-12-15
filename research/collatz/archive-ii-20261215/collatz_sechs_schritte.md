# Eine exakte Trefffrist nach einzelnen Halbierungen

Wir verwenden die verkürzte Collatz-Abbildung mit den Schritten $O(x)=(3x+1)/2$ auf ungeraden und $E(x)=x/2$ auf geraden Zahlen. Die gemeinsame Trefffrist eines Starts $n$ ist das kleinste $B$, für das es $0<m<n$ und $0\le i,j\le B$ mit $T^i(n)=T^j(m)$ gibt.

## Satz und Treffer

Seien $s\ge100$, $H=3s$ und $a=(9/8)^s$. Wähle $n>10$ durch
$$
 n+5=8^s u,\qquad 3^{2s-1}u\equiv15\pmod{64},\qquad n\equiv1\pmod{3^{2H+12}} .
$$
Die ersten zwei Bedingungen bilden eine Restklasse modulo $2^{H+6}$; der chinesische Restsatz liefert unendlich viele $n$. Ihre gemeinsame Trefffrist beträgt genau $H+6$.

Tatsächlich ist $m=(n+5)/3-5$ eine kleinere positive ganze Zahl; $u$ ist durch 3 teilbar. Beide Starts haben die ersten $H$ Schritte $(OOE)^s$, da sie modulo $2^H$ mit dem Zyklus $-5,-7,-10,-5$ übereinstimmen. Ein Dreierschritt multipliziert den um 5 verschobenen Zustand mit $9/8$. Danach stehen die beiden Bahnen bei $3z-5,z-5$ mit $z=3^{2s-1}u$. Die nächsten Wörter sind $EEEOEE$ und $EOEEEO$. Bei $z=15$ enden beide bei 2. Beim Übergang von $z$ zu $z+64$ bleiben die Paritäten fest und beide Endwerte wachsen um 9. Also treffen die Bahnen bei Schritt $H+6$ zusammen.

## Reduktion der unteren Schranke auf fünf Fälle

Ein Treffen mit beiden Zeiten höchstens $H+5$ ließe sich auf der großen Bahn bis zu Schritt $H+5$ fortsetzen. Die Vergleichsbahn hätte dann höchstens $2H+10$ Schritte. Verfolge diese vom Endwert $(3a(n+5)-7)/32$ rückwärts. Für weniger als fünf Rückschritte bleibt der Wert größer als $n$: In der Koordinate $x+1$ liefert jeder Rückschritt mindestens den Faktor $2/3$, und $a>1000$.

Nach fünf Rückschritten hat der Wert die Form $3^g a(n+5)-V$. Die vollständige Liste der Paare $(V,g)$ ist
$$
 (5,0),\ (2,-1),\ (3,-1),\ (3,0),\ (7,1).
$$
Zum Nachrechnen beginne beim rationalen Anteil $-7/32$ und wende fünfmal wahlweise $D(x)=2x$ oder $A(x)=(2x-1)/3$ an. Die Liste lässt sich mit exakter Bruchrechnung reproduzieren:

```python
from fractions import Fraction
from itertools import product

pairs = set()
for word in product("DA", repeat=5):
    x = Fraction(-7, 32)
    for letter in word:
        x = 2*x if letter == "D" else (2*x-1)/3
    if x.denominator == 1:
        pairs.add((-int(x), 1-word.count("A")))
assert pairs == {(5,0), (2,-1), (3,-1), (3,0), (7,1)}
```

Der Anteil $3^g a(n+5)$ ist nach fünf Schritten für jedes Wort ganzzahlig. Darum muss auch der rationale Anteil ganzzahlig sein. Die Liste darf zusätzliche, im Einzelfall nicht durchlaufene Möglichkeiten enthalten.

## Zwei Hilfswerte für die restlichen Rückschritte

Nach weiteren $t$ Rückschritten mit $p$ Anwendungen von $A$ beträgt die Steigung bezüglich $n$
$$ \lambda=3^{2s+g-p}2^{t-H}. $$
Bis einschließlich $p=P=2s+g+1$ lässt sich der Rückweg parallel vom negativen Hilfswert $-V$ aus ganzzahlig verfolgen: Der Unterschied $\lambda(n+5)$ ist ganzzahlig, weil $8^s\mid n+5$ und $3\mid n+5$. Schreibe den negativen Hilfswert als $-v$. Dann ist der reale Zustand $\lambda(n+5)-v$. Der Betrag $v$ läuft vorwärts unter der Abbildung mit ungeradem Schritt $(3x-1)/2$ und geradem Schritt $x/2$ in $t$ Schritten zu $V$.

Am Schnitt $p=P$ wird der positive Hilfswert $w_c=6\lambda_c-v$ verwendet (der Index $c$ bezeichnet den Schnitt). Dies ist die affine Auswertung beim Startparameter $n=1$. Wir zeigen unten in allen Fällen $t\ge H$, $w_c\ge1$. Danach bleibt der Hilfswert $w$ ganzzahlig, weil sein Unterschied zum echten Wert $\lambda(n-1)$ ist und $p\le2H+10$. Gültige ganzzahlige Rückschritte bewahren Positivität. Außerdem ist $w+1\le6\lambda$: Vor den $t$ Schritten gilt $w+1=6a3^g-V+1$, und in der verschobenen Koordinate multipliziert $A$ mit $2/3$, während $D$ verdoppelt und eins abzieht. Würde der reale Wert $w+\lambda(n-1)$ kleiner als $n$, müsste $\lambda<1$ und somit $1\le w\le4$ gelten. Der Hilfswert $w_c$ müsste also auf der positiven Vorwärtsbahn eines der Starts 1 bis 4 liegen. Alle diese Bahnen bleiben bei höchstens 8.

**Zielbetrag 2 oder 3.** Auf einer Betragsbahn zu 2 oder 3 kann weder 5 noch 7 vorkommen, da beide im Zyklus über 10 liegen. Auch 1 ist ausgeschlossen. Unter den ungeraden Eingängen ist daher höchstens einmal 3, jeder andere ist mindestens 9. Folglich gilt durch Multiplikation der Schrittverhältnisse
$$ v\le (13/12)V\,2^t(9/26)^p. $$
Der Faktor $13/12$ berücksichtigt die 3. Für $g\in\{-1,0\}$ und $p\le P$ folgt
$$ v/\lambda\le 11(162/169)^s<1/4. $$
Also ist $\lambda>4$ und der reale Wert bleibt größer als $n$. Am Schnitt ist $\lambda_c=2^{t-H}/3>4$, also $t\ge H$ und $w_c>(6-1/4)4>8$. Ein späterer kleinerer Start ist damit ausgeschlossen.

**Zielbetrag 7.** Hier ist $g=1$ und $v\ge5$: Die kleineren Beträge laufen zur 1. Bei der Multiplikation der ungeraden Faktoren $3-1/x$ liefern die Eingänge 5 und 7 paarweise das Produkt 8, da auf 5 immer 7 folgt. Allenfalls die letzte 5 bleibt ungepaart. Die übrigen ungeraden Eingänge liefern mindestens $\sqrt8$. Deshalb
$$ v\le 7\frac{\sqrt8}{14/5}\,2^{t-3p/2},\qquad
 v/\lambda\le \frac{7}{3}\frac{\sqrt8}{14/5}\frac98<8/3 $$
für $p\le2s+2$. Es folgt $\lambda>15/8$, und der reale Wert bleibt größer als $n$. Am Schnitt ist $\lambda_c=2^{t-H}/3\ge8/3$ und $w_c>(6-8/3)(8/3)>8$.

**Zielbetrag 5.** Hier ist $g=0$ und $v\ge5$. Jede 5 als Eingang ist mit der folgenden 7 gepaart, da der Endwert 5 ist. Also $v\le5\,2^{t-3p/2}$ und $t\ge3p/2$. Für $p\le2s$ ergibt dies $\lambda\ge1$ und $v\le5\lambda$; der reale Wert ist mindestens $n$. Am Schnitt $p=2s+1$ gilt $d=t-H\ge2$, $\lambda_c=2^d/3$ und $v\le5\sqrt{9/8}\,\lambda_c<6\lambda_c$. Daher ist $w_c=2^{d+1}-v$ positiv und ungerade, denn der Schnitt endet mit $A$.

Ein späterer kleinerer Start würde, wie oben gezeigt, $1\le w\le4$ und $\lambda<1$ liefern. Die positive Bahn von $w$ müsste den ungeraden Wert $w_c$ mit affiner Steigung $\lambda_c/\lambda>4/3$ erreichen. Die einzige solche Verbindung ist $3\to5$ mit Steigung $3/2$: Man prüft $3,5,8,4,2,1$ und den anschließenden Zyklus $1,2$ mit Umlaufsteigung $3/4$. Dann wäre $w_c=5$ und $2^d/3<3/2$, also $d=2$ und $v=3$. Doch 3 gelangt im Betragssystem über 4 und 2 zur 1, nie zur 5. Damit ist der letzte Fall ausgeschlossen.

Der Beweis verwendet weder eine empirische Collatz-Verifikationsgrenze noch eine Annahme über Konvergenz. Er gilt für die angegebenen Restklassen.
