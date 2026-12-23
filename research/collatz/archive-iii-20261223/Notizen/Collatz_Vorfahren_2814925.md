# Wie lange kann eine Collatz-Bahn allen kleineren Startbahnen ausweichen?

**18. Dezember 2026 · [Projektbeiträge 2814921, 2814925 und 2814955](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=2814548)**

Für jede ganze Zahl $K\ge2$ gibt es einen Startwert $a$ mit $1<a<2^K$, für den die Werte der Bahn bis einschließlich Schritt $2K$ auf **keiner** Bahn mit kleinerem positivem Start vorkommen. Für die kleinere Bahn gilt dabei keinerlei Zeitgrenze.

Lean 4.19.0 hat diese Aussage und eine Variante mit endlicher Suche geprüft. Die Zählung in Abschnitt 4 und die Kontrolle einer externen Behauptung in Abschnitt 5 sind davon getrennt. Die [Aufgabe von Left to Solve](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Wikipedia/CollatzConjecture.lean#L53) verlangt das Erreichen der 1 für alle positiven Starts. Sie bleibt offen.

## 1. Was der Zeitgewinn bedeutet

Sei $C(x)=x/2$ bei geradem $x$, sonst $C(x)=3x+1$. Für $a>1$ setzen wir

$$
\begin{aligned}
G(a)&=\min\{i:\exists\,0<b<a,\ j\ge0,\ C^i(a)=C^j(b)\},\\
F(a)&=\min\{\max(i,j):0<b<a,\ i,j\ge0,\ C^i(a)=C^j(b)\}.
\end{aligned}
$$

Das Minimum einer leeren Menge sei unendlich. Es gilt $G\le F$. Aus dem Satz folgt für jedes $K\ge2$

$$
\max_{1<a<2^K} F(a)\ \ge\ \max_{1<a<2^K}G(a)\ \ge\ 2K+1.
$$

Damit scheidet $2\log_2 a$ als allgemeine obere Trefffrist für alle $a>1$ aus. Auch ein Abstieg unter $a$ ist bis Schritt $2K$ ausgeschlossen, weil er ein Treffen mit $j=0$ wäre.

**Eine wichtige Einschränkung.** Der Satz liefert zu jedem $K$ einen Zeugen. Er verspricht keine verschiedenen Zeugen für verschiedene $K$. Wenn die unten gewählten kleinsten Vorfahren nicht gegen unendlich gehen, tritt einer von ihnen für unbeschränkt große $K$ auf. Seine Bahn enthält dann unbeschränkt große Werte $3^K-1$ und die Vermutung wäre falsch. Andernfalls gilt $\limsup_{a\to\infty}G(a)/\log_2 a\ge2$. Diese Alternative ergibt sich aus dem Beweis. Die frühere [asymptotische Zählung für viele Starts im selben Größenintervall](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=2812748) beantwortet eine andere Frage.

Die Endlichkeit von $G(a)$ für jedes $a>1$ wäre bereits äquivalent zur Vermutung. Aus der Vermutung folgt ein Treffen mit der Bahn von 1. Umgekehrt erreicht die kleinere Bahn nach starker Induktion die 1 und besucht sie wegen des Zyklus $1,4,2,1$ auch nach dem Treffen wieder.

## 2. Beweis über den kleinsten Vorfahren

Setze $M=2^K-1$ und $y=3^K-1$. Dann gilt

$$
C^{2s}(M)=2^{K-s}3^s-1\quad(0\le s\le K).
$$

Vor jedem der ersten $K$ Schrittpaare ist der Wert ungerade. Der folgende Schritt verdreifacht ihn und addiert eins. Danach folgt die Halbierung. Insbesondere erreicht $M$ den Zielwert $y$.

**Niemand aus dem Bereich $1\le x\le M$ erreicht $y$ früher als nach $2K$ Schritten.** Durch Fallunterscheidung nach der Parität gilt $2(C^2(x)+2)\le3(x+2)$. Ein einzelner Schluss-Schritt zu einem Wert ungleich 1 modulo 3 kann nur eine Halbierung sein. Somit folgt für $t\le2K-1$ und $C^t(x)=y\equiv2\bmod3$

$$
y+2\le(3/2)^{K-1}(x+2)\le(3/2)^{K-1}(2^K+1)<3^K+1=y+2.
$$

Die strikte Ungleichung benutzt $K\ge2$. Damit ist eine frühere Ankunft ausgeschlossen.

Wähle jetzt den kleinsten positiven Start $a$, der $y$ jemals erreicht. Es gilt $a\le M$ und $a>1$, weil $y\ge8$ nicht auf der Bahn von 1 liegt. Sei $C^t(a)=y$. Bei einem Treffen $C^i(a)=C^j(b)$ mit $0<b<a$ und $i\le t$ folgt

$$
C^{j+t-i}(b)=y.
$$

Das widerspricht der Minimalität von $a$. Da $t\ge2K$, folgt die Behauptung. Das Argument verlangt keine Entscheidung darüber, ob eine beliebige einzelne Bahn den Zielwert verfehlt.

## 3. Variante mit endlicher Suche

Für eine beliebige vorgegebene ganze Frist $J\ge0$ der kleineren Bahn wähle den kleinsten positiven Start $a\le M$, der $y$ in höchstens

$$
D(a)=2K+(M-a)J
$$

Schritten erreicht. Die Suche ist endlich und $M$ selbst ist zulässig. Ein Treffen mit $i\le2K$, $j\le J$ würde für $b<a$ zu einer Ankunft in $j+t-i\le D(a)+J\le D(b)$ führen. Das widerspricht der Auswahl. Mit $J=2K$ erhält man also eine endliche Suche für die gemeinsame Frist. Die Grenze $D$ gilt für die Suche nach einem schwer zu treffenden Start, **nicht** für die Zeit bis zur 1 oder zu einem Treffen.

In der Datei **CollatzAncestor.lean** steht $k=K-1$. Die Sätze heißen **longAvoidance** und **finiteWitness**. Die Datei enthält eine eigene Definition der gewöhnlichen Abbildung über die Parität modulo 2 und verwendet nur Std. Beide Axiomlisten enthalten ausschließlich propext, Classical.choice und Quot.sound. Der veröffentlichte Code wurde aus den zwei Beiträgen wieder zusammengesetzt, byteweise verglichen und erneut geprüft. Es gab keinen Pull Request für die offene Hauptaussage.

## 4. Wie viele verschiedene hohe Werte erzwingen lange Wartezeiten?

Dieser Abschnitt ist eine informelle Ergänzung. Setze $0<\sigma<2$ fest, $T=\lfloor\sigma N\rfloor$, $\lambda=\log_2 3$ und

$$
p=\frac{1+(\lambda-1)\sigma/2}{\lambda},\qquad
B=2^{N+1}(3/2)^{\lceil T/2\rceil}.
$$

Sei $S$ die verkürzte Abbildung mit $S(x)=(3x+1)/2$ für ungerades $x$ und $S(x)=x/2$ sonst. Kein positiver Start unter $2^N$ überschreitet $B$ in den ersten $T$ gewöhnlichen Schritten. Denn $S(x)+1\le(3/2)(x+1)$, für jede gerade Eingabe genügt der Faktor 1, und es gibt höchstens $\lceil T/2\rceil$ ungerade Eingaben. Ein letzter unvollständiger Schritt kostet höchstens einen zusätzlichen Faktor 2.

Betrachte die Menge $Y$ der **verschiedenen** Endwerte $S^{N-1}(n)>B$ für $2^{N-1}\le n<2^N$. Mit der binären Entropie $H_2(p)=-p\log_2p-(1-p)\log_2(1-p)$ gilt

$$
|Y|=\Theta_\sigma\left(2^{NH_2(p)}/\sqrt N\right),\qquad
\sum_{a=2}^{2^N-1}\min\bigl(|Y|,\max(0,G(a)-T-1)\bigr)\ge |Y|.
$$

Für die zweite Aussage ordne jedem $y\in Y$ den kleinsten positiven Vorfahren $a$ und seine erste Ankunftszeit $t$ zu. Dann ist $T<t<G(a)$ und verschiedene Ziele geben verschiedene Paare $(a,t)$. Dies zählt Zeitpunkte über alle Starts hinweg. Viele Zeitpunkte können auf denselben Start entfallen.

Für die erste Aussage schreibe $b=N-1$. Jede Folge von $b$ Paritäten der verkürzten Abbildung tritt genau einmal im Startintervall auf. Bei $r$ ungeraden Buchstaben ist der formale Endwert $(3^r n+U)/2^b$. Der ungerade Koeffizient $3^r$ legt für ganzzahligen Endwert genau eine Klasse modulo $2^b$ fest. Eine falsche Parität erzeugt einen Zweiernenner, der später nicht mehr verschwinden kann. Durch Anwenden der formalen Zweige auf 0 folgt $0\le U/2^b\le(3/2)^b$. Daher erfordert ein Endwert über $B$ mindestens $pN-O(1)$ ungerade Buchstaben. Da $p>1/2$, fällt die Folge der Binomialkoeffizienten darüber für große $N$ mindestens geometrisch ab. Die Stirlingformel liefert die obere Schranke.

Wähle für die untere Schranke

$$
r=\left\lceil\frac{N+2+(\lambda-1)\lceil T/2\rceil}{\lambda}\right\rceil=pN+O(1).
$$

Wegen $p<1$ gilt schließlich $r\le b$. Jeder der Endwerte ist mindestens $3^r>B$. Fixiere $1/\lambda<v<p$. Bei einem festen positiven Anteil der Wörter enthält jeder Anfang der Länge $j$ mindestens $vj$ ungerade Buchstaben. Um das zu sehen, wiederhole das Wort periodisch und bilde die Teilsummen $A_i$ der Indikatoren für ungerade Buchstaben minus $v$. Die Minima $m_i=\min_{j\ge i} A_j$ existieren wegen des positiven Zuwachses $r-bv$ pro Periode. Sie steigen über eine Periode insgesamt um $r-bv$, pro Schritt um höchstens 1. Bei jedem strikten Anstieg gilt $A_i=m_i$ und alle nachfolgenden Summen sind größer. Jede solche Verschiebung liefert daher ein geeignetes Wort. Mitteln über die zyklischen Verschiebungen gibt einen Anteil von mindestens $(r-bv)/b$.

Auf diesen Wörtern gilt durch Summation der additiven Beiträge an den ungeraden Eingaben

$$
U/3^r\le\sum_{j\ge0}2^j/3^{1+vj}<\infty.
$$

Bei gleichem Endwert und festem $r$ liegen die möglichen Starts folglich in einem Intervall beschränkter Länge. Damit bleibt bis auf einen konstanten Faktor die volle Zahl $\binom br$ verschiedener Endwerte. Dies liefert die untere Schranke.

## 5. Externe Behauptung und unabhängige Rechenprobe

Im [geprüften Quellstand von CollatzLayerA](https://github.com/AIDoctrine/CollatzLayerA/blob/5e27e335c8a1bca3b0cf2f89ee593d7bbe6d08fd/CollatzLayerA_v8_1_FINAL.lean#L2289-L2290) wird als Axiom behauptet, jeder Start $n\ge2^{71}$ mit $n\equiv3\bmod4$ habe einen Abschnitt ab Beginn von höchstens 200 Schritten mit höchstens 44 ungeraden und mindestens 71 geraden Eingaben. Für $n=2^{100}-1$ wechseln sich die Eingaben in den ersten 200 Schritten genau ab, beginnend mit einer ungeraden. Die Zahl der geraden Eingaben ist also nie größer als die der ungeraden. Das widerlegt diese Zusatzannahme. Es ist kein Gegenbeispiel zur Collatz-Vermutung.

Für alle $K=2,\ldots,20$ wurden die kleinsten Vorfahren separat durch Zusammenführen der bereits besuchten Bahnen berechnet. Sobald eine Bahn einen alten Wert trifft, sind alle Folgewerte bereits erfasst. Der Test würde bei einem neuen Zyklus abbrechen. Bei einem unbeschränkten unbekannten Verlauf wäre die Laufzeit nicht abgesichert. Im getesteten Bereich endete die Rechnung vollständig.

| $K$ | Kleinster Vorfahr | Erste Ankunft $t$ | Untergrenze $G(a)$ |
|---:|---:|---:|---:|
| 5 | 27 | 15 | 16 |
| 9 | 447 | 54 | 55 |
| 13 | 4 255 | 69 | 70 |
| 20 | 459 759 | 75 | 76 |

```python
def step(n):
    return n//2 if n%2==0 else 3*n+1

def checks(limit=20):
    goals = {3**k-1:k for k in range(2,limit+1)}
    old = {1,2,4}
    found={}
    for n in range(2,2**limit):
        x=n
        new=set()
        while x not in old:
            assert x not in new
            if x in goals:
                k=goals[x]
                assert n<=2**k-1 and len(new)>=2*k
                found[k]=(n,len(new))
            new.add(x)
            x=step(x)
        old.update(new)
        if n==2**n.bit_length()-1 and n>2:
            k=n.bit_length()
            a,t=found[k]
            x=a
            for i in range(t):
                x=step(x)
            assert x==3**k-1
            g=t+1
            print(k,a,t,'>=',g)
    assert len(found)==limit-1

def check_claim():
    x=2**100-1
    odd=0
    for t in range(1,201):
        odd+=x%2
        x=step(x)
        assert odd==(t+1)//2
        assert odd>44 or t-odd<71
    assert x==3**100-1

if __name__=='__main__':
    check_claim()
    checks()
```
