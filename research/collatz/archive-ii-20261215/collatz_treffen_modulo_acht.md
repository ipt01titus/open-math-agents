# Synchrone Collatz-Treffen mit ungerader Schrittzahl modulo d

Sei $T(x)=x/2$ für gerade und $T(x)=(3x+1)/2$ für ungerade positive ganze Zahlen. Schreibe $p_k(x)$ für die Zahl ungerader Eingänge in den ersten $k$ verkürzten Schritten. Für $d\ge1$ setzen wir $x\sim_d y$, wenn für ein $k\ge0$ sowohl $T^k(x)=T^k(y)$ als auch $p_k(x)\equiv p_k(y)\pmod d$ gilt. Ein Treffer bleibt bei jeder gemeinsamen Fortsetzung ein Treffer. Insbesondere ist dies eine Äquivalenzrelation. Jedes kleinste Element einer Klasse hat keinen kleineren Vergleichsstart dieses Typs; alle übrigen Elemente haben einen.

## Im Einzugsgebiet der 1

Für einen Start, der 1 erreicht, seien $t$ seine erste Treffzeit und $p=p_t(x)$. Die vollständige Klassenkennzahl ist
$$I_d(x)=t-2p\pmod {2d}.$$
Der Wert bleibt bei späteren Besuchen der 1 gleich, denn ein Umlauf $1,2,1$ erhöht $(t,p)$ um $(2,1)$. Zwei gleichzeitige Treffer mit Odd-Zahlen gleich modulo $d$ kann man bis zur nächsten 1 fortsetzen; dann stimmen die Kennzahlen überein. Umgekehrt haben Starts mit gleicher Kennzahl dieselbe Parität von $t$. Gehe auf beiden Bahnen bis zur größeren ihrer zwei ersten Treffzeiten. Dort stehen beide bei 1, und ihre Odd-Zahlen unterscheiden sich wegen der Kennzahl um ein Vielfaches von $d$. Die Starts $2^j$, $0\le j<2d$, realisieren alle Kennzahlen. Damit gibt es hier genau $2d$ Klassen.

Für $d=8$ sind die kleinsten Vertreter, **geordnet nach Kennzahl 0 bis 15**,
$$1,2,4,8,16,31,47,71,107,91,103,155,175,111,167,251.$$
Eine endliche Ganzzahlrechnung bis 251 belegt Konvergenz und Minimalität für diese Liste. Jeder weitere konvergente Start oberhalb 251 hat einen kleineren Vertreter aus der Liste. Für 27 und 16 liegt der erste gemeinsame Endwert bei 2 nach 69 Schritten, mit 41 bzw. 33 ungeraden Eingängen. Die gewöhnlichen Schrittzahlen zum angegebenen Treffen sind 110 und 102.

## Bei einem anderen Zyklus

Sei ein positiver Zyklus der verkürzten Abbildung von minimaler Länge $L$ gegeben. Fixiere einen Zykluspunkt $c$, und sei $P$ die Odd-Zahl eines Umlaufs. Ein Start im Einzugsgebiet hat bei einem Besuch von $c$ die Daten $(t,p_t\bmod d)$. Andere Besuche verschieben diese Daten um ganzzahlige Vielfache von $(L,P\bmod d)$. Zwei Starts sind genau dann äquivalent, wenn ihre Daten sich um ein solches Vielfaches unterscheiden: Man kann dann den früheren Besuch bis zum späteren fortsetzen. Umgekehrt kann jeder synchrone Treffer bis zu einem Besuch von $c$ fortgesetzt werden. Reduktion der ersten Koordinate auf $0,\ldots,L-1$ ergibt höchstens $Ld$ Klassen.

Alle $Ld$ Klassen kommen vor. Der Zyklus enthält keine Vielfachen von 3: Eine ungerade Vorwärtsoperation liefert einen Wert ungleich 0 modulo 3, Halbieren erhält diese Eigenschaft, und reine Halbierungen bilden keinen positiven Zyklus. Von jeder positiven Einheit $u$ modulo 3 kann man rückwärts eine ungerade Eingabe erreichen, die ebenfalls Einheit ist. Verdopple $u$ zunächst, bis der Rest modulo 9 entweder 2 oder 8 ist. Unter den Resten $1,2,4,8,7,5$ in dieser zyklischen Reihenfolge sind höchstens drei Verdopplungen nötig. Der Rückschritt $v\mapsto(2v-1)/3$ ist dann gültig und führt zu einer ungeraden positiven Einheit. So lässt sich jeder gewünschte Odd-Zähler $j=0,\ldots,d-1$ mit höchstens $K=4(d-1)$ Rückschritten realisieren. Fülle durch Verdopplungen auf eine einheitliche Länge auf. Von $c$ aus liefern die Rückweglängen $K,\ldots,K+L-1$ und die $d$ Zähler genau $Ld$ verschiedene Datenklassen.

## Bei einer nicht schließlich periodischen Bahn

Seien $u_i=T^i(u_0)$ paarweise verschieden. Wähle $u_0$ als Einheit modulo 3, gegebenenfalls nach Weglassen eines Anfangsstücks; ein ungerader Eingang tritt nach endlich vielen Halbierungen auf. Alle $u_i$ bleiben dann Einheiten. Von jedem $u_i$ lassen sich wie oben $d$ Starts konstruieren, die es nach genau $K$ Schritten mit verschiedenen Odd-Zählern modulo $d$ erreichen. Die Gruppen für verschiedene $i$ sind disjunkt als Mengen von Äquivalenzklassen: Ein synchroner Treffer würde, genügend weit fortgesetzt, $u_{i+a}=u_{i'+a}$ für dasselbe $a$ erzwingen. Innerhalb einer Gruppe bleibt die Differenz der Zähler auch nach jeder Fortsetzung erhalten.

In die Gegenrichtung kann man die $d$ Starts zu $u_0$ mit beliebig vielen weiteren Verdopplungen voranstellen. Für jede zusätzliche Länge $j\ge1$ entstehen $d$ weitere Klassen. Bei einem Treffen zweier verschiedener Längen oder einem Treffen mit einer der Gruppen oben müsste sich wiederum ein Wert der nichtperiodischen Bahn wiederholen.

Daraus folgt sogar eine untere Zählschranke. Sei $R_d(X)$ die Zahl **aller** Klassenminima bis $X$. Falls eine nicht schließlich periodische Bahn existiert, gilt bei festem $d$
$$R_d(X)\ \ge\ d\big(\log_2 X + \log_{3/2} X\big)-O_{u_0,d}(1).$$
Jeder Rückschritt vergrößert seinen positiven Eingang höchstens um den Faktor 2. Die Vertreter aus der Gruppe $i$ sind deshalb höchstens $2^K u_i\le 2^K(3/2)^i(u_0+1)$, weil $T(x)+1\le (3/2)(x+1)$. In der Gegenrichtung sind sie höchstens $2^{K+j}u_0$. Zählt man in beiden Richtungen die bis $X$ garantierten Gruppen, erhält man die Formel. Sobald ein Vertreter höchstens $X$ ist, gilt dies auch für sein Klassenminimum.

**Offene Folgerung.** Eine obere Schranke $R_d(X)=o(\log X)$ würde nichtperiodische Bahnen ausschließen, lässt jedoch zusätzliche Zyklen zu. Für $d=8$ ist Collatz äquivalent dazu, dass es insgesamt nur die 16 oben genannten Klassenminima gibt. Das Argument liefert keine solche globale obere Schranke und keine universelle Trefffrist.

## Endliche Kontrolle

```python
def step(x):
    return (3*x+1)//2 if x % 2 else x//2

roots = {}
for n in range(1, 252):
    x, p = n, 0
    for t in range(1000):
        if x == 1:
            break
        p += x % 2
        x = step(x)
    else:
        raise AssertionError(n)
    roots.setdefault((t-2*p) % 16, n)
assert [roots[i] for i in range(16)] == [
    1, 2, 4, 8, 16, 31, 47, 71, 107, 91, 103, 155, 175, 111, 167, 251
]

x, y, a, b = 27, 16, 0, 0
for _ in range(69):
    assert x != y
    a, b = a + x % 2, b + y % 2
    x, y = step(x), step(y)
assert (x, y, a, b) == (2, 2, 41, 33)
```
