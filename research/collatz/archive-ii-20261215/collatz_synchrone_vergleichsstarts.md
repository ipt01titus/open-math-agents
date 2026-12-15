# Wie viele kleinere Collatz-Starts lassen sich zur selben Zeit treffen?

Sei $T(x)=x/2$ für gerade und $T(x)=(3x+1)/2$ für ungerade ganze Zahlen. Ein Vergleichsstart $0<m<n$ heißt hier Zeuge zur Zeit $k$, wenn $T^k(m)=T^k(n)$ und beide Bahnen unter ihren ersten $k$ Eingängen gleich viele ungerade haben. Sind es $p$, dann treffen sie sich auch nach genau $k+p$ Schritten der gewöhnlichen Collatz-Abbildung. Ein früheres Treffen ist erlaubt.

**Satz.** Für $k,L\ge1$ sind die Starts mit weniger als $L$ Zeugen zur Zeit $k$ eine Vereinigung von Restklassen modulo $2^k$ unter den positiven ganzen Zahlen. Der Anteil dieser Klassen ist höchstens
$$
 E(k,L)=2^{-k}\sum_{p=0}^k\min\!\left\{\binom{k}{p},L\varphi(3^p)\right\},\qquad \varphi(1)=1.
$$
Insbesondere ist $E(1000,1)<8.13\cdot10^{-12}$, und $E(1000,10^6)<3.74\cdot10^{-10}$. Die Ergebnisse gelten auch als relative natürliche Dichten in jeder festen Progression mit ungeradem Modul, weil dort alle Klassen modulo $2^k$ gleich oft vorkommen.

**Beweis.** Jedes Paritätswort der Länge $k$ entspricht genau einer Klasse modulo $2^k$. Induktiv ändern sich nach einem vorgegebenen Präfix der Länge $i$ die beiden möglichen Werte des nächsten Paritätsbits gegensinnig: Erhöht man den Start um $2^i$, wächst der Zustand nach $i$ Schritten um die ungerade Zahl $3^{p_i}$, wobei $p_i$ die bisherigen ungeraden Eingänge zählt. Für das Wort $w$ mit ungeraden Positionen $0\le j_1<\dots<j_p<k$ ergibt die Iteration
$$
2^k T^k(n)=3^p n+C_w,\qquad C_w=\sum_{a=1}^p 2^{j_a}3^{p-a}.
$$
Bei festem $p$ sind alle $C_w$ verschieden. Für $p>0$ bestimmt die Zweierbewertung des Summenwerts die erste Position $j_1$. Nach Abzug von $2^{j_1}3^{p-1}$ wiederholt man das Argument. Außerdem ist $C_w$ für $p>0$ teilerfremd zu 3, denn modulo 3 bleibt nur die letzte Zweierpotenz übrig.

Gruppiere bei festem $p$ die Wörter nach $C_w\bmod 3^p$. In der Gruppe eines Startworts $w$ liefert jedes Wort $v$ mit $C_v>C_w$ einen eigenen Zeugen
$$
m=n-(C_v-C_w)/3^p.
$$
Die Zahl ist ganzzahlig. Aus $3^p m+C_v=2^k T^k(n)$ folgt, dass $m$ die eindeutige Startklasse des Wortes $v$ modulo $2^k$ hat, denn $3^p$ ist ungerade. Also gilt tatsächlich $T^k(m)=T^k(n)$. Auch $m>0$ ist automatisch erfüllt: Nichtpositive ganze Zahlen bleiben bei der erweiterten Abbildung nichtpositiv. Umgekehrt muss jeder Zeuge dieselbe Gleichung erfüllen und entsteht auf diese Weise. In jeder Gruppe haben nur die bis zu $L$ größten Konstanten weniger als $L$ größere. Es gibt höchstens $\varphi(3^p)$ Gruppen und insgesamt $\binom kp$ Wörter. Das ergibt die Summe.

**Asymptotik.** Für jedes feste $L$ geht $E(k,L)$ exponentiell gegen null. Stärker gilt dies auch für $L=\lceil 2^{\alpha k}\rceil$, falls $0\le\alpha<1-\tfrac12\log_2 3$. Wähle hierfür $b$ zwischen $1/2$ und $(1-\alpha)/\log_2 3$. Für $p\le bk$ ist der Beitrag höchstens $(k+1)L3^{bk}/2^k$. Für $p>bk$ ist er höchstens die Wahrscheinlichkeit, dass bei $k$ fairen Münzwürfen mehr als $bk$ Köpfe auftreten. Beide Terme fallen exponentiell.

**Warum ein allgemeiner Abstieg weiterhin fehlt.** Für konvergente Starts sei $I(n)=t-2p$, mit $t$ verkürzten Schritten bis zur ersten 1 und $p$ ungeraden Eingängen davor. Spätere Besuche der 1 ändern diesen Wert nicht, weil der Zyklus $1,2,1$ zwei Schritte und einen ungeraden Eingang hat. Haben zwei Starts einen gemeinsamen Endwert bei gleichen Schritt- und Odd-Zahlen, so kann man beide bis zum selben Besuch der 1 fortsetzen; folglich müssen ihre $I$-Werte übereinstimmen. Bei 27 ist $I=70-2\cdot41=-12$, bei allen positiven Starts unter 27 liegt $I$ zwischen 0 und 4. Somit hat 27 für kein $k$ einen Zeugen dieses Typs. Das Beispiel konvergiert und widerlegt ausschließlich die Universalität der zusätzlichen Synchronitätsbedingung.

## Exakte Kontrolle

```python
from fractions import Fraction
from math import comb

def upper(k, witnesses):
    return Fraction(sum(
        min(comb(k, p), witnesses * (2 * 3**(p-1) if p else 1))
        for p in range(k+1)
    ), 2**k)

assert upper(1000, 1) < Fraction(813, 10**14)
assert upper(1000, 10**6) < Fraction(374, 10**12)

def first_passage(n):
    steps = odds = 0
    while n != 1:
        odd = n % 2
        n = (3*n+1)//2 if odd else n//2
        steps += 1
        odds += odd
    return steps, odds

assert first_passage(27) == (70, 41)
assert {t-2*p for t, p in map(first_passage, range(1, 27))} == set(range(5))
```

Der Zählbeweis verwendet weder eine numerische Collatz-Verifikationsgrenze noch die Konvergenz beliebiger Bahnen. Es wird keine Priorität für das Resultat beansprucht.
