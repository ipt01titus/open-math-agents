# Von einem synchronen Collatz-Treffer zu allen Resten der ungeraden Schrittzahl

Es sei $T(x)=x/2$ bei geradem und $T(x)=(3x+1)/2$ bei ungeradem positivem $x$. Schreibe $p_h(x)$ für die Zahl ungerader Eingänge in den ersten $h$ verkürzten Schritten. Zwei Starts treffen sich synchron, wenn sie zu derselben Zeit denselben Wert haben. Für einen Treffer modulo $d$ wird zusätzlich Gleichheit ihrer Zähler modulo $d$ verlangt. Beide Beziehungen bleiben bei gemeinsamer Fortsetzung erhalten.

## Der Vergleichsstart und seine Frist

Verwende $F(m)=3m+2^{v_2(m)}$. Diese Abbildung wurde bereits als „replacement function“ zur Beschreibung der ungeraden Collatz-Schritte untersucht (Steven M. Tylock, *Revised Collatz Graph Explains Predictability*, 2021, https://vixra.org/pdf/2109.0071v1.pdf). Die folgenden Zählungen benutzen die ursprüngliche Zeit der verkürzten Collatz-Abbildung.

Sei $s_j$ die Zahl der Schritte, die $m$ bis einschließlich seines $j$-ten ungeraden Eingangs benötigt; $s_0=0$. Diese Zeiten sind alle endlich, weil eine positive ganze Zahl nur endlich viele aufeinanderfolgende Halbierungen zulässt. Es gilt
$$
F^j(m)=2^{s_j} T^{s_j}(m),\qquad F^j(m)\le4^j m,\qquad s_j\le\lfloor\log_2 m\rfloor+2j.
$$
Denn $2^hT^h(m)$ bleibt bei einer Halbierung unverändert. Bei einem ungeraden Eingang hat es Zweierbewertung $h$, und der Übergang zum nächsten Wert ist genau $F$. Die zweite Schranke folgt aus $F(x)\le4x$, die dritte aus $2^{s_j}\le F^j(m)$. Der Start $F^j(m)$ erreicht denselben Zustand wie $m$ zur Zeit $s_j$ durch lauter Halbierungen. Zu jeder Zeit $h\ge s_j$ ist daher
$$
T^h(F^j(m))=T^h(m),\qquad p_h(F^j(m))=p_h(m)-j .
$$

Treffen sich $n$ und $m$ synchron zur Zeit $k$, wähle $j$ als den Rest von $p_k(m)-p_k(n)$ modulo $d$, zwischen 0 und $d-1$. Dann ist $F^j(m)$ ein Vergleichsstart für einen Treffer modulo $d$ spätestens zur Zeit
$$
\max\{k,\lfloor\log_2 m\rfloor+2j\}.
$$
Für einen **kleineren** Vergleichsstart genügt $F^j(m)<n$. Eine von $j$ unabhängige hinreichende Bedingung ist $4^{d-1}m<n$.

Beispiel: $27$ und $1$ stehen nach 70 Schritten bei 1. Ihre Odd-Zähler sind 41 und 35. Für $d=8$ ist $j=2$; $F^2(1)=16$. Also hat 27 mit 16 sogar einen kleineren Treffer modulo 8, obwohl die pauschale Größenbedingung in diesem Beispiel nicht greift.

## Vergleich der Zählungen

Sei $R_d(X)$ die Zahl der verschiedenen Klassen, die einen Vertreter in $[1,X]$ besitzen. Die Zahl ist dieselbe wie die Zahl der Klassenminima bis $X$. Hier bedeutet $d=1$ gewöhnliches synchrones Treffen ohne Zählerbedingung. Für ganze $X,d\ge1$ gilt
$$
R_d(X)\le d R_1(X),\qquad
R_d(4^{d-1}X)\ge d R_1(X).
$$

Für die obere Schranke wähle in jeder vertretenen gewöhnlichen Klasse eine gemeinsame Treffzeit für ihre endlich vielen Vertreter bis $X$. Dort unterscheiden die Zähler höchstens $d$ Klassen. Für die untere Schranke wähle je gewöhnlicher Klasse einen Vertreter $m\le X$. Die $d$ Starts $m,F(m),\ldots,F^{d-1}(m)$ liegen alle in seiner gewöhnlichen Klasse. Ihre Zähler sind modulo $d$ bei jeder ausreichend späten gemeinsamen Betrachtung paarweise verschieden. Daher können sie auch zu keinem früheren Zeitpunkt einen modularen Treffer miteinander gehabt haben.

Für die endliche Zählung $R_{d,h}(X)=\#\{(T^h(n),p_h(n)\bmod d):1\le n\le X\}$ gilt die obere Schranke für jedes $h$ und die untere schon für $h\ge\lfloor\log_2 X\rfloor+2(d-1)$: Die oben konstruierten Vertreter sind dann alle zusammengetroffen. Es ist keine Konvergenzannahme nötig.

Insbesondere ist $R_8(X)=o(\log X)$ genau dann, wenn $R_1(X)=o(\log X)$. Eine obere Schranke für alle positiven Starts liefert die Umrechnung allein nicht.

## Wenn die ungeraden Schritte exakt übereinstimmen müssen

Sei $a$ ein hypothetischer Start mit paarweise verschiedenen Vorwärtswerten. Für jedes $X\ge a$ setze $L=\lfloor\log_2(X/a)\rfloor$. Dann liegen die Zahlen $2^i F^j(a)$ mit $i,j\ge0$, $i+2j\le L$, alle in $[1,X]$. Sie liegen in **paarweise verschiedenen** Klassen für synchrones Treffen mit exakt gleichen Odd-Zählern. Bei unterschiedlichen $i$ würde ein ausreichend weit fortgesetzter Treffer $T^{h-i}(a)=T^{h-i'}(a)$ erzwingen. Bei gleichem $i$ und verschiedenen $j$ bleiben die Zähler bei gemeinsamer Fortsetzung um $j-j'$ verschieden. Damit erzwingt bereits eine einzige nicht schließlich periodische Bahn mindestens
$$
\sum_{j=0}^{\lfloor L/2\rfloor}(L-2j+1)
=\left\lfloor (L+2)^2/4\right\rfloor
$$
verschiedene solcher Klassen bis $X$. Eine globale obere Schranke von $o((\log X)^2)$ würde also nicht schließlich periodische Bahnen ausschließen. Zusätzliche periodische Zyklen wären gesondert zu behandeln. Die benötigte obere Schranke ist unbewiesen.

## Endliche Kontrolle der Formeln

```python
def data(n, h):
    p = 0
    for _ in range(h):
        odd = n % 2
        p += odd
        n = (3*n+1)//2 if odd else n//2
    return n, p

def lift(n):
    return 3*n + (n & -n)

for m in range(1, 513):
    b = m
    for j in range(8):
        h = m.bit_length()-1 + 2*j
        y, p = data(m, h)
        assert data(b, h) == (y, p-j)
        b = lift(b)
for d in range(1, 5):
    for X in (10, 31, 97):
        h = X.bit_length()-1 + 2*(d-1)
        def count(B, modulus):
            return len({(y, p % modulus) for n in range(1, B+1)
                        for y, p in [data(n, h)]})
        assert count(X, d) <= d*count(X, 1) <= count(4**(d-1)*X, d)
assert data(27, 70) == (1, 41) and data(1, 70) == (1, 35)
```
