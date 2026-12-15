# Treffzeiten für die Collatz-Bahnen von 3z−5 und z−5

Für ganze $z\ge6$ sei $x=3z-5$, $y=z-5$. Wir zählen Schritte der verkürzten Abbildung $T$, die gerade Zahlen halbiert und ungerade Zahlen auf $(3x+1)/2$ abbildet. Ein Treffen bis $h$ bedeutet $T^i(x)=T^j(y)$ mit $0\le i,j\le h$. Jede verkürzte Bahn ist eine Teilfolge der gewöhnlichen Collatz-Bahn. Ein positives Zertifikat von $h$ Schritten ergibt deshalb eine Frist von höchstens $2h$ gewöhnlichen Schritten auf jeder Bahn. Alle Dichteangaben beziehen sich auf die natürliche Dichte unter den ganzzahligen Parametern $z$.

## Eine aus dem Startwert berechenbare Frist

Sei $r=\lfloor v_2(z)/3\rfloor$, wobei $v_2$ die Zahl der Zweierfaktoren zählt. Setze $u=9^r z/8^r$. Für $8\mid z$ durchlaufen beide Bahnen die Schritte ungerade, ungerade, gerade. Für einen Startwert $w\equiv-5\pmod8$ gilt nach diesen drei Schritten $T^3(w)+5=9(w+5)/8$. Das Paar hat daher nach $3r$ Schritten wieder die Ausgangsform, mit Parameter $u$ und $8\nmid u$.

Definiere eine endliche Menge $S$ von Resten modulo $2^{16}$ wie folgt. Für den Repräsentanten $b$ starte die ganzzahligen Rechnungen bei $X=3b-5$, $Y=b-5$ und $D=1$. In jedem Schritt erhöhe $D$ um die Differenz der Paritätsbits von $X$ und $Y$ und wende dann $T$ auf beide an. Nimm $b$ in $S$ auf, wenn $8\nmid b$ und bis Schritt 16 gleichzeitig $X=Y$ und $D=0$ eintreten.

**Satz.** Liegt $u\bmod 2^{16}$ in $S$, treffen die Bahnen spätestens nach $3r+16$ verkürzten Schritten zusammen. Die Menge aller Parameter, für die diese Bedingung greift, hat Dichte $1957/14336$ (rund 13,65 Prozent).

Für den Nachweis der Übertragbarkeit schreibe $u=b+2^{16}t$. Beide Paritätswörter der ersten 16 Schritte bleiben fest. Nach $k$ Schritten haben die beiden affinen Ausdrücke in $t$ die Steigungen $2^{16-k}3^{1+p}$ und $2^{16-k}3^q$, wobei $p,q$ die bisherigen ungeraden Eingänge zählen. Die Bedingung $D=1+p-q=0$ macht die Steigungen gleich. Die Gleichheit beim Repräsentanten gilt dann für die gesamte Klasse. Die Verwendung negativer Repräsentantenwerte bei der Rechnung ist unbedenklich, weil dieselben ganzzahligen Paritätsformeln gelten.

Die endliche Rechnung liefert 7828 Reste in $S$. Bei festem $r$ schreibt man $z=8^r v$; die Bedingung $9^rv\bmod 2^{16}\in S$ wählt genau 7828 der $2^{16}$ Klassen für $v$ aus und erzwingt $8\nmid v$. Diese Mengen sind für verschiedene $r$ disjunkt. Ihr Dichteschwanz ab $r=R$ ist höchstens $8^{-R}$, weil alle darin liegenden Zahlen durch $8^R$ teilbar sind. Somit ergibt die geometrische Summe $(7828/65536)(8/7)=1957/14336$.

## Untere Schranke für verfehlte Fristen

**Satz.** Für jedes feste $h\ge1$ hat die Menge der $z$, für die innerhalb von $h$ verkürzten Schritten kein Treffen stattfindet, natürliche Dichte mindestens
$$
2^{-h}{h\choose\lfloor h/2\rfloor}.
$$
Für $h=1000$ sind das mehr als 2,5225 Prozent. Die Schranke lässt unterschiedliche Treffzeitpunkte auf den beiden Bahnen zu.

**Beweis.** Auf einer Klasse modulo $2^h$ sind alle betrachteten Paritätswörter fest. Als Funktionen von $z$ haben die beiden Endpunkte zu Zeiten $i,j$ Steigungen $3^{1+p_i}/2^i$ und $3^{q_j}/2^j$. Wegen der ungeraden Zähler können die Steigungen nur für $i=j$ gleich sein. In diesem Fall ist außerdem $D_i=1+p_i-q_i=0$ notwendig. Ein Paar verschiedener affiner Steigungen kann nur für einen einzigen Wert von $z$ Gleichheit erzeugen. Bei festem $h$ gibt es endlich viele Klassen und Zeitpaare. Daher existiert die behauptete Dichte, und die endlich vielen Einzelgleichheiten tragen nichts dazu bei.

Wähle nun den Rest von $z$ modulo $2^h$ gleichverteilt und decke die Bits von unten nach oben auf. Sind $k<h$ Bits bekannt, so ist der Pfad bis zur $k$-ten Iteration bestimmt, soweit er die bisherigen Paritätsentscheidungen betrifft. Zwischen den beiden möglichen Fortsetzungen um ein Bit ändern sich die Zustände zum Zeitpunkt $k$ jeweils um eine ungerade Zahl: Beim Übergang von $z$ zu $z+2^k$ betragen die Änderungen $3^{1+p_k}$ und $3^{q_k}$. Daher kippen beide nächsten Paritätsbits. Ob sie übereinstimmen, ist schon vor dem Aufdecken bekannt. Stimmen sie überein, bleibt $D$ konstant. Andernfalls steigt oder fällt $D$ mit jeweils bedingter Wahrscheinlichkeit $1/2$.

Man kann den Zufallsrest äquivalent mit zwei unabhängigen Folgen fairer Vorzeichen erzeugen. Bei verschiedenen Paritäten entscheidet das nächste Vorzeichen der ersten Folge über die Richtung der Änderung von $D$, bei gleichen entscheidet die zweite Folge zwischen den beiden Fortsetzungen. Jede Verzweigung ist fair. Bis zum Horizont $h$ werden höchstens $h$ Vorzeichen der ersten Folge verbraucht. Bleibt die bei 1 beginnende Irrfahrt für ihre ersten $h$ Vorzeichen positiv, so bleibt auch $D$ positiv. Von den $2^h$ Vorzeichenwörtern erfüllen nach dem Spiegelungsprinzip genau $\binom{h}{\lfloor h/2\rfloor}$ diese Bedingung: Für $s\ge0$ Aufwärtsschritte mit $2s\ge h$ beträgt die Zahl der zulässigen Wörter mit diesem Endpunkt $\binom hs-\binom h{s+1}$, was beim Summieren teleskopiert. Zusammen mit dem Argument über die Steigungen folgt die Behauptung.

## Reproduzierbare endliche Rechnung

```python
from collections import Counter

counts = Counter()
for b in range(2**16):
    x, y, d = 3*b - 5, b - 5, 1
    for _ in range(16):
        a, c = x % 2, y % 2
        d += a - c
        x = (3*x + 1)//2 if a else x//2
        y = (3*y + 1)//2 if c else y//2
        if d == 0 and x == y:
            counts[b % 8] += 1
            break
assert [counts[k] for k in range(8)] == [844, 518, 1432, 906, 396, 658, 906, 3012]
assert sum(counts[k] for k in range(1, 8)) == 7828
```

Der Anteil von 13,65 Prozent bezeichnet die Reichweite des angegebenen Zertifikats. Weitere Parameter können ebenfalls zusammentreffen. Die untere Schranke bezieht sich auf diesen einen Vergleichsstart und auf die verkürzte Abbildung. Für den universellen Induktionsschritt müsste jeder Start $n>1$ eine Bahn mit kleinerem Start treffen oder selbst unter $n$ fallen. Beide Sätze lassen diesen Schritt offen.
