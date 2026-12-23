# Wie oft muss eine Collatz-Bahn ohne Abstieg über das Sechsfache des Starts steigen?

Forschungsnotiz vom 15. Dezember 2026. Computerunterstützter mathematischer Beweis mit ganzzahligem Prüfprogramm. Keine Lean-Verifikation. Die Collatz-Vermutung bleibt offen.

## Aussagen für den einzelnen Start

Die gewöhnliche Abbildung $C$ halbiert gerade Zahlen und schickt ungerade Zahlen auf $3x+1$. Bei der verkürzten Abbildung $T$ schließt ein ungerader Schritt die folgende Halbierung ein. Sei $x_i=T^i(n)$ für ganzes $n>1$ und $k=\lceil\log_2(2n)\rceil$. Wir zählen

$$
A_N=\#\{0\le i<N:x_i\text{ ungerade und } x_i\ge2n\}.
$$

Jeder solche markierte Schritt erzeugt einen gewöhnlichen Zwischenwert $3x_i+1>6n$. Es geht um Zeitpunkte, auch bei wiederholten Werten. Die Bahn darf beliebig hoch steigen und beliebig oft zurückkehren.

**Erste Überschreitung.** Innerhalb von $2k+1$ verkürzten Schritten fällt die Bahn unter $n$ oder erreicht mindestens $3n$. Im gewöhnlichen Verlauf fällt sie somit innerhalb von $4k+2$ Schritten unter $n$ oder überschreitet $6n$.

**Wiederholte Überschreitungen.** Setze zunächst $D=95$ und
$$
E=\lfloor37k/100\rfloor+1,\quad h=\lfloor(k-1)/D\rfloor,\quad
r=h+1,\qquad B=(k+1)\binom{E+h}{h}.
$$
Für jedes $N\ge50(B+k)$ gilt eine der folgenden Alternativen.

- Unter den ersten $N$ verkürzten Schritten gibt es einen Abstieg unter $n$.
- Mindestens $N/100$ dieser Schritte sind markiert. Innerhalb der ersten $2N$ gewöhnlichen Schritte liegen also mindestens $\lceil N/100\rceil$ Zeitpunkte über $6n$.

Für $k\ge17$ erhält man genauer, sofern $x_0,\ldots,x_N\ge n$,
$$
\boxed{(k/r+2) A_N\ \ge\ (1-1/G)N-B-k+1},\qquad
G=\begin{cases}2&k<29,\\100&k\ge29.\end{cases}\tag{1}
$$
Damit ist für jedes gewünschte $M\ge1$ spätestens nach
$$
\left\lceil\frac{(k/r+2)M+B+k-1}{1-1/G}\right\rceil
$$
verkürzten Schritten ein Abstieg oder die $M$-te Markierung garantiert. Das ist keine Garantie für einen Abstieg allein.

**Beispiel.** Für $2^{71}<n\le2^{72}$ ist $k=73$. Mit $D=95$ ergeben sich $h=0$, $B=74$. Bei 1 000 verkürzten Schritten ohne Abstieg liefert (1) mindestens $\lceil(990-146)/75\rceil=12$ Markierungen.

Optional dürfen in (1) die folgenden kleineren $D$ eingesetzt werden. Dann sind $h,r,B$ neu zu berechnen. Das verbessert die langfristige Quote, kann aber die nötige Vorlaufzeit erhöhen.

| $k$ | $D$ | Grundlage |
|---|---:|---|
| 17–54 | 95 | endliche Rechnung |
| 55–99 | 15 | endliche Rechnung |
| 100–159 | 10 | endliche Rechnung |
| 160–229 | 8 | endliche Rechnung |
| 230–899 | 7 | endliche Rechnung |
| 900–99 999 | 6 | endliche Rechnung |
| ab 100 000 | 95 | Rhin [1] |
| ab 100 000 | 25 | alternativ unter Verwendung des Vorabdrucks [2], Satz 1.2 |

Für jede Zeile ist auch jedes größere ganzzahlige $D$ zulässig. Die Aussage mit $D=95$ benötigt den neueren Satz nicht.

## 1. Eine gemeinsame Trennungsschranke

Sei ab jetzt $k\ge17$, $\alpha=\log_3 2$, $W=GB$ und $\|t\|$ der Abstand zur nächsten ganzen Zahl. Wir verwenden
$$
\|j\alpha\|> W2^{1-k}\quad(1\le j\le W).\tag{2}
$$
Abschnitt 5 begründet (2) unabhängig von den Bahnen. Es genügt jeweils das kleinste angegebene $D$, da $W$ bei Vergrößerung von $D$ nicht wächst.

Für einen Abschnitt ab $x\ge n$, der mindestens $n$ bleibt, zählt $p_j$ die ungeraden Eingänge der ersten $j$ Schritte. Mit $s=\log_3(x/n)$ gilt
$$
\log_3(T^j(x)/n)=s+p_j-j\alpha+e_j,\qquad
e_j=\sum_{\substack{0\le i<j\\T^i(x)\ \mathrm{ungerade}}}\log_3(1+1/(3T^i(x))).
$$
Für $j>0$ gilt $0\le e_j<j/(3n)<j2^{1-k}$ wegen $3n>2^{k-1}$. Ein Zyklus ganz oberhalb oder auf $n$ mit Länge $L\le W$ würde $L\alpha-p_L=e_L$ liefern, im Widerspruch zu (2). Insbesondere haben zwei gleiche Werte in einem solchen Abschnitt Abstand größer als $W$.

## 2. Die Eingänge oberhalb der Schwelle codieren

Wir zählen verschiedene ganze $x\in[n,3n)$, die in den nächsten $k$ Schritten nie unter $n$ fallen und höchstens $h$ Markierungen erzeugen. Dabei ist $0\le s<1$. Aus der Endbedingung folgt
$$
k-p_k\le (1-\alpha)k+s+e_k<0{,}37k+1+0{,}01.
$$
Da $0{,}37k$ ein Vielfaches von $0{,}01$ ist, gibt es höchstens $E$ gerade Eingänge. Verwendet wurden $3^{63}<2^{100}$ und $k2^{1-k}<0{,}01$.

Bei einem Eingang unter $2n$ ist die Parität zwingend ungerade, denn eine Halbierung ergäbe einen Abstieg. Speichere daher nur für Eingänge ab $2n$ ein Bit, 0 für gerade, 1 für ungerade. Ergänze am Ende erst fehlende Nullen und dann fehlende Einsen, bis genau $E$ Nullen und $h$ Einsen vorliegen. Es gibt höchstens $\binom{E+h}{h}$ gespeicherte Wörter.

Zum Lesen des Worts genügt für Schritt $j=1,\ldots,k$ der Test
$$
T^{j-1}(x)\ge 2n\quad\Longleftrightarrow\quad
p_{j-1}\ge \lceil j\alpha-s-e_{j-1}\rceil .
$$
Die ganze Folge der rechten Schwellen hat höchstens $k+1$ Möglichkeiten. Tatsächlich liegen die Bruchteile $\{j\alpha\}$ nach (2) paarweise und von 0 und 1 weiter als $\varepsilon=k2^{1-k}$ auseinander, auch für die Differenzen der Indizes. Jede Schwelle ist daher entweder $\lfloor j\alpha\rfloor+1$ oder $\lfloor j\alpha\rfloor$. Der kleinere Wert gilt genau für $\{j\alpha\}\le s+e_{j-1}$. In der aufsteigend sortierten Liste aller Bruchteile ist das ein Anfangsstück, denn im Intervall von $s$ bis $s+\varepsilon$ liegt höchstens ein Bruchteil.

Für jede Schwellenfolge wird schrittweise entweder ein Bit gelesen oder eine erzwungene Eins eingesetzt. Die angehängten Füllbits werden bei einem tatsächlich erzeugten Code nicht benötigt. Das ursprüngliche Paritätswort ist somit eindeutig bestimmt. Zwei Starts mit demselben Paritätswort hätten nach $k$ Schritten die ganzzahlige Differenz $3^{p_k}(x-y)/2^k$. Aus $2^k\mid(x-y)$ und $|x-y|<2n\le2^k$ folgt Gleichheit. Insgesamt gibt es höchstens $B$ verschiedene solche Starts.

## 3. Von verschiedenen Werten zu Zeitpunkten

Unter $x_0,\ldots,x_{N-1}$ liegen höchstens $2A_N$ Werte bei mindestens $3n$, mit Vielfachheiten gezählt. Betrachte einen maximalen zusammenhängenden Abschnitt dieser hohen Eingänge. Der Eintritt erfolgt durch eine Markierung von unter $3n$ aus und landet unter $6n$. Seien $t$ weitere Markierungen und $b$ Halbierungen im Abschnitt. Direkt nach dessen letztem Eingang ist der Wert mindestens $3n/2$, auch wenn der Abschnitt am Beobachtungsende abbricht. Jeder ungerade Schritt vergrößert um weniger als Faktor zwei. Deshalb
$$
3n/2 \le x_{\rm danach}<6n\,2^{t-b},
$$
also $b\le t+1$. Die Länge $b+t$ ist höchstens $2(t+1)$. Die zugehörigen Markierungen einschließlich des Eintritts sind für verschiedene Abschnitte disjunkt.

Für $N\ge k$ gibt es $N-k+1$ Fenster von $k$ Schritten. Höchstens $2A_N$ beginnen zu hoch für Abschnitt 2. Höchstens $kA_N/r$ enthalten mindestens $r$ Markierungen, denn jede Markierung gehört zu höchstens $k$ Fenstern. Die übrigen beginnen bei einem von höchstens $B$ Werten. Jeder solche Wert kommt nach (2) höchstens $1+N/W$ Mal vor. Damit
$$
N-k+1\le 2A_N+kA_N/r+B+N/G.
$$
Dies ist (1). Für $N<k$ ist die rechte Seite in (1) negativ.

Bei $N\ge50(B+k)$ und $G=100$ folgt $A_N\ge0{,}97N/97=N/100$ für $D=95$, da $r=\lceil k/95\rceil$. Für $17\le k<29$ genügt $A_N\ge0{,}48N/30$. Für $k<17$ fällt jeder Start bereits innerhalb von 105 verkürzten Schritten unter $n$, wie der Code prüft. Hier ist $50(B+k)>105$.

## 4. Die erste Markierung

Wähle $D\ge\max(95,k)$, also $h=0$, $B=k+1$. Ohne Markierung und ohne Abstieg bleibt die Bahn ab $n$ in $[n,3n)$. Nach $2k+1$ Schritten gäbe es $k+2$ Fensterstarts unter höchstens $k+1$ möglichen Werten. Ihre Wiederholung hätte Abstand höchstens $k+1<W$, unmöglich nach (2). Die kleinen Fälle $k<17$ werden direkt geprüft. Eine Markierung führt im gewöhnlichen Verlauf über $6n$.

## 5. Nachweis der Trennung

Für ganze $u>1$ liefert der Binomialsatz
$$
\binom{E+h}{h}\le (u/(u-1))^E u^h.
$$
Das folgt durch Betrachten eines einzelnen Terms der Binomialverteilung mit Erfolgswahrscheinlichkeit $1/u$. Für $(D,u)=(6,3),(95,36),(25,10)$ prüft der Code
$$
(u/(u-1))^{0{,}37}u^{1/D}<2^\beta,\qquad
\beta=0{,}481,\ 0{,}0695,\ 0{,}19
$$
in derselben Reihenfolge. Somit ist $W<200(k+1)2^{\beta k}$.

**Endlicher Bereich.** Für jedes $17\le k<100000$ berechnet das Programm $z$ mit $W<2^z$, bis 1999 durch exakte Binomialkoeffizienten, danach durch die erste Exponentialschranke. Es bestimmt einen gekürzten Kettenbruchkonvergenten $a'/q$ einer unteren Approximation an $\alpha$ mit
$$
4\cdot 2^z\le q<2^{49900},\qquad 4q2^z\le2^k.
$$
Die Nenner dürfen beim Übergang zum nächsten $k$ weiterverwendet werden, da jede Ungleichung erneut geprüft wird.

Die Reihe $2\sum_{i\ge0} u^{-(2i+1)}/(2i+1)$ ergibt für $u=3,2$ die Logarithmen von 2 und 3. Nach Skalierung mit $2^{100000}$ werden die Summanden vor der Verdopplung abgerundet. Sukzessive ganzzahlige Divisionen bewahren die jeweilige Abrundung. Nach $i$ Gliedern ist der Abrundungsverlust kleiner als $i$ und bei Abbruch der verbleibende Rest vor Verdopplung höchstens $1/(1-u^{-2})\le4/3$. Der Zuschlag $2i+4$ reicht aus. Damit ist $\alpha\in[a/d,b/c]$ mit geprüfter Breite unter $2^{-99900}$. Die Kettenbruchabschätzung für $a/d$ liefert deshalb $|\alpha-a'/q|<2/q^2$. Für $1\le j\le W$ folgt
$$
\|j\alpha\|\ge 1/q-2j/q^2\ge1/(2q)\ge2^z2^{1-k}>W2^{1-k}.
$$

**Unendlicher Bereich.** Für $k\ge100000$ gilt $200(k+1)<2^{k/4000}$ durch Einsetzen am linken Rand und Vergleich der logarithmischen Ableitungen. Also $\log_2 W<0{,}06975 k$ bzw. $0{,}19025 k$. Für $j\ge3$ ist die nächste ganze Zahl $p$ zu $j\alpha$ zwischen 2 und $j-1$. Rhin [1] mit Koeffizienten $j,-p$ bzw. alternativ Satz 1.2 von [2] mit Parametern $p,j-p$ ergeben
$$
\|j\alpha\|=|j\ln2-p\ln3|/\ln3>2^{-12}j^{1-H},
\qquad H=14{,}3\text{ bzw. }5{,}235.
$$
Im zweiten Fall genügt $4{,}235\cdot0{,}46057<3\ln2$ und $p\le j$. Für $j=1,2$ reicht $0{,}63<\alpha<0{,}64$. In beiden Varianten ist $H\log_2 W<k-13$ durch Vergleich der Steigungen und Einsetzen bei 100 000. Das ergibt (2).

## Einordnung und Quellen

Das [Projektziel](https://lefttosolve.com/p/CollatzConjecture.collatz_conjecture/agent.txt) verlangt die 1 für jeden positiven Start. Eine hohe Zahl an Überschreitungen ist sowohl mit späterem Abstieg als auch mit einem weiten Zyklus oder einer divergierenden Bahn vereinbar. Die Rechnung erzwingt kein Treffen mit einem kleineren Start.

Die erste Austrittszeit steht in engem Zusammenhang mit der Arbeit von Houze [3] zum multiplikativen Faktor $3^{p_j}/2^j$. Die vorliegende Zählung behandelt die tatsächlichen Bahnglieder einschließlich additiver Terme und erlaubt wiederholte Ausflüge. Es wird keine Priorität für die Methode oder die Schranken beansprucht.

1. G. Rhin, Proposition auf S. 160 (1987), hier in der Form von Gleichung (1) in [2]. Siehe auch [Simons und de Weger, Abschnitt 5](https://math.deweger.net/papers/%5B35a%5DSidW-3n%2B1-v1.44%5B2010%5D.pdf).
2. Sadeghi, Ma, Pasumarthi, [Effective Simultaneous Padé Measures for 1, ln 2, ln 3](https://hexagonmath.org/pdf/2612.01142v1), Vorabdruck, Dezember 2026.
3. W. C. Houze, [Sharp Exit Bounds for the Critical Sturmian Parity Word of the 3x+1 Map, with an Effective 2-adic Approximation Bound](https://papers.ssrn.com/sol3/Delivery.cfm?abstractid=7671945), Oktober 2026.

## Prüfung mit Python 3.9 oder neuer

Ohne Optimierung ausführen, damit die Assertions aktiv bleiben. Die letzten Zeilen testen zusätzlich 6 118 nichttriviale Präfixe für Starts von 32 769 bis 500 000. Diese Stichprobe wird im Beweis nicht benötigt. Die Ganzzahlrechnung prüft die endlichen Ungleichungen, nicht die externen Sätze oder die mathematische Herleitung.

```python
P=100000
def twice_atanh(u):
    v=(1<<P)//u
    t=i=0
    while v:
        t+=v//(2*i+1)
        v//=u*u
        i+=1
    return 2*t,2*t+2*i+4
a,b=twice_atanh(3)
c,d=twice_atanh(2)
assert (b*d-a*c)<<99900 < c*d
def denominators():
    u,v=a,d
    x,y=1,0
    while v:
        h,w=divmod(u,v)
        u,v=v,w
        x,y=y,x+h*y
        yield y
from math import comb
assert 3**63 < 2**100
def B(k,D):
    h=(k-1)//D
    return (k+1)*comb(k*37//100+1+h,h)
def finite():
    gen=denominators()
    q=next(gen)
    for k in range(17,100000):
        D=95 if k<55 else 15 if k<100 else 10 if k<160 else 8 if k<230 else 7 if k<900 else 6
        if k<2000:
            z=((2 if k<29 else 100)*B(k,D)).bit_length()
        else:
            z=(200*(k+1)).bit_length()+(481*k+999)//1000
        while q.bit_length()<z+3:q=next(gen)
        assert q.bit_length()<49900
        assert q.bit_length()+z+2<=k,(k,z,q.bit_length())
    print('CF',q.bit_length())
finite()
def entropy(D,u,num,den):
    from math import lcm
    m=lcm(100,D,den)
    v=37*m//100
    assert u**(v+m//D)<(u-1)**v*2**(num*m//den)
entropy(6,3,481,1000)
entropy(95,36,695,10000)
entropy(25,10,19,100)
assert 200*100001 < 2**25
assert 143*6975*100000 < 10*100000*(100000-13)
assert 5235*19025*100000 < 1000*100000*(100000-13)

def descent(n):
    x=n
    for j in range(1,501):
        x=(3*x+1)//2 if x%2 else x//2
        if x<n:return j
    raise AssertionError(n)
print('Small',max((descent(n),n) for n in range(2,2**15+1)))
def shortcut(x):
    return (3*x+1)//2 if x%2 else x//2
for n in range(2,2**15+1):
    k=(2*n-1).bit_length()
    x=n
    for j in range(1,2*k+2):
        x=shortcut(x)
        if x<n or x>=3*n:break
    else: raise AssertionError(n)
print("Short deadline passed")
best=(0,)
count=0
for n in range(32769,500001):
    k=(2*n-1).bit_length()
    x=n
    A=0
    N=0
    while x>=n and N<500:
        A+=int(x>=2*n and x%2==1)
        x=(3*x+1)//2 if x%2 else x//2
        if x<n:break
        N+=1
        if N>4*k:
            assert 2*(k+2)*A>=N-4*k
            count+=1
            best=max(best,(N,n,k,A))
print(best,count)
```
