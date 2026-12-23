# Wann verteilen sich die beiden Collatz-Zähler gleichmäßig auf Restklassen?

Forschungsnotiz vom 15. Dezember 2026. Die Herleitung ist ein Papierargument mit drei externen Eingaben. Sie ist weder in Lean verifiziert noch ein Nachweis der Collatz-Vermutung. Für die Schlussfolgerungen wird keine Priorität beansprucht.

## Fragestellung

Für gerade positive Zahlen sei $T(x)=x/2$, für ungerade $T(x)=(3x+1)/2$. Der gewöhnliche Collatz-Schritt $C$ lässt bei ungeradem Eingang die anschließende Halbierung zunächst weg. Ein übersprungener Wert $3x+1$ ist größer als $x$. Für den ersten Eintritt in $[1,R]$ stimmen daher die Eintrittswerte beider Regeln überein. Das gilt auch für $R=1$, die eigentliche Frage des [Projekts](https://lefttosolve.com/p/CollatzConjecture.collatz_conjecture/agent.txt). Der Start 1 braucht null Schritte.

Für ganze $1\le R<X$ und einen Start $x$ seien $t$ die erste Eintrittszeit unter $T$, $p$ die Zahl ungerader Eingänge davor und $y=T^t(x)$ der Eintrittswert. Die gewöhnliche Zeit ist $t+p$. Wir zählen nur endliche Eintritte. Gleichverteilung von $(t,p)$ modulo $d$ ist gleichbedeutend mit Gleichverteilung von $(t,t+p)$ modulo $d$, da die Umrechnung bijektiv ist.

Sei $S$ eine feste nichtleere Menge positiver ganzer Zahlen mit $x\in S\iff T(x)\in S$. Beispiele sind alle positiven Zahlen, das Einzugsgebiet der 1 und, falls nichtleer, die Menge der Gegenbeispiele. Wir betrachten ein beliebiges Startintervall $I\subset[1,X]$ und ein beliebiges Intervall $J$ nichtnegativer ganzer Schrittzahlen. Für jedes $y\le R$ sei $N_y(a,b)$ die Zahl der Starts in $I\cap S$ mit diesem Eintrittswert, $t\in J$ und $(t,p)\equiv(a,b)\pmod d$. Setze $N_y=\sum_{a,b}N_y(a,b)$ und

$$
\Delta_S(X,R,d)=\sup_{I,J}\frac1{2X}\sum_{y=1}^R\sum_{a,b\bmod d}
\left|N_y(a,b)-\frac{N_y}{d^2}\right|.
$$

Die Abweichungen werden für jeden Eintrittswert getrennt gebildet. Die Normierung erfolgt mit $X$. Eine seltene einzelne Zielzahl kann also große relative Fehler haben. Dieser Unterschied ist für die Umkehrung wichtig.

## Ergebnis

Schreibe $\alpha=\log_3 2$, $H=\log(X/R)$ mit natürlichem Logarithmus und $W=\sqrt H$. Definiere

$$
D(W)=\min_{q\in\mathbb N,\ q\ge1}\{q+W\|q\alpha\|\},
\qquad \|u\|=\min_{r\in\mathbb Z}|u-r|.
$$

Für $R\to\infty$ und $X/R\to\infty$ und beliebige positive ganze Moduln $d=d(X)$ gilt unter [1–3]

$$
\boxed{\Delta_S(X,R,d)\longrightarrow0
\quad\Longleftrightarrow\quad d=o(D(W)).}
$$

Die obere Schranke $\Delta_S\ll d/D(W)$ für $H\ge1$ benötigt nur [1] und gilt auch für festes $R$. Die Umkehrung benutzt [2,3] und die wachsende Eintrittsschranke. Es geht um das oben definierte Maß mit Start- und Zeitintervallen. Aus der Umkehrung folgt keine Aussage über das Scheitern der Gleichverteilung nach Zusammenwerfen aller Eintrittswerte und Zeitintervalle.

Die Zahl $D(W)$ wächst unbeschränkt, da $2^q\ne3^r$ für $q>0$ und jedes ganze $r$. Für $W\ge1$ gilt $D(W)\le2\sqrt W$. Unter den $m+1$ Punkten $j\alpha$ modulo 1 mit $0\le j\le m=\lfloor\sqrt W\rfloor$ haben zwei auf dem Kreis Abstand höchstens $1/(m+1)$. Die Differenz ihrer Indizes liefert $D(W)\le m+W/(m+1)\le 2\sqrt W$. Daher braucht man nur endlich viele Nenner zu prüfen. Besonders genaue rationale Näherungen an $\alpha$ können die Skala verkleinern. Die vierte Wurzel von $H$ ist lediglich eine obere Schranke für ihre Größenordnung.

## 1. Wenige Wechsel der Eintrittsdaten

Färbe die Zahlen von 1 bis $3X$ mit dem vollständigen Tripel $(y,t,p)$, bei fehlendem Eintritt mit einem eigenen Symbol. Sei $K$ die Zahl maximaler einfarbiger Intervalle. Die Zugehörigkeit zu $S$ hängt bei jedem endlichen Eintritt allein von $y$ ab.

Zwei Nachbarn seien nach $h$ Schritten ausgeglichen, wenn sie dann denselben Wert und dieselbe Anzahl ungerader Eingänge haben. Das hängt nur vom Startrest modulo $2^h$ ab. Bei Erhöhung um $2^h$ bleiben die Paritäten fest und der Endwert steigt um $3^p$. Nach [1] beträgt der Anteil nicht ausgeglichener Reste $O((1+h)^{-1/2})$. Ausgeglichene Nachbarn haben gleiche Farbe, sofern keiner zuvor oder zu diesem Zeitpunkt eingetreten ist. Da jeder Zielwert höchstens zwei direkte Vorgänger hat, gibt es höchstens $R(2^{h+1}-1)$ Starts mit Eintritt bis $h$. Somit gilt

$$
K\ll 1+X/\sqrt{1+h}+2^h+R2^h\ll X/W
$$

mit $h=\lfloor H/(2\log 2)\rfloor$. Insbesondere ist $R+1\ll X/W$.

## 2. Zwei lokale Vergleiche

Sei $M(Y)$ das Zählmaß der endlichen Tripel von Starts bis $Y$, für reelles $0\le Y\le3X$. Für $v\in\mathbb Z^2$ verschiebt $U_v$ die beiden Zähler um $v$ und erhält $y$. Für $c=2$ mit $v=(1,0)$ oder $c=2/3$ mit $v=(1,1)$ gilt, sofern $cY\le3X$,

$$
\|M(cY)-cU_vM(Y)\|_1\le12(K+R+1). \tag{1}
$$

Für $c=2$ zählt man zuerst die geraden Starts $2n$ mit $n\le Y$. Bis auf höchstens $R$ Starts im Zielbereich ist ihr Tripel das verschobene Tripel von $n$. Dies gilt auch für Nichteintritt, den wir als Masse null werten. Die Partner $2n-1$ verdoppeln diese Zählung mit höchstens $K$ Farbwechseln und einem Randfehler. Jeder geänderte Eintrag kostet in der Einsnorm höchstens zwei.

Für $c=2/3$ betrachtet man zuerst $n\equiv2\pmod3$. In jedem der höchstens $K$ Teilintervalle weicht ihre Zahl um höchstens $2/3$ von einem Drittel der Länge ab. Der bijektive Übergang $u=(2n-1)/3$ zu ungeraden Vorgängern erreicht die ungeraden Zahlen bis $2Y/3$ mit höchstens einem Randfehler. Wieder gibt es höchstens $R$ Ausnahmen durch sofortigen Eintritt. Die Partner $u+1$ vervollständigen die Zählung mit höchstens $K$ Farbwechseln und einem Randfehler. Im letzten Paar lässt man einen etwaigen Partner außerhalb des Bereichs weg. Die abgeschätzten Fehler liegen innerhalb von (1).

### Eine einzelne Zeit trägt wenig Masse

Für den späteren Zeitfenstervergleich benötigen wir $\#\{x\le X:t(x)=t_0\}\ll X/W$ gleichmäßig für endliche $t_0$. Hier genügt die gröbere Färbung nur nach Zeit. Sei $A_t(Y)$ ihre Zählfunktion, $K_t$ die Zahl ihrer Intervallanfänge bis $3X$. Sei $e_t$ die Anzahl der $n$ mit Zeit $t$, für die $2n$ oder ein zulässiger Vorgänger $(2n-1)/3$ bereits in $[1,R]$ liegt. Es gilt $\sum K_t\le K$ und $\sum e_t\le2R$.

Beginne mit $Y=X$, $t=t_0$. Wähle $c=2$ bei $Y<3X/2$, sonst $c=2/3$. Die obige Zählung mit Partner $u-1$ statt $u+1$ für die ungeraden Vorgänger liefert

$$
 A_{t+1}(cY)\ge cA_t(Y)-\tfrac43 K_t-2e_t-K_{t+1}.
$$

Ein fehlender linker Partner ist stets ein Intervallanfang, auch bei $u=1$. Für die ungeraden Vorgänger stammen $4K_t/3$ aus der Auswahl des Restes 2. Für die geraden Vorgänger kann dieser Term entfallen. Durch $cY\ge X$ teilen und mit $cY,t+1$ weitergehen. Die Größen bleiben in $[X,3X)$. Sobald die Zeitfarbe im endlichen Bereich nicht vorkommt, endet die Rechnung. Summation liefert $A_{t_0}(X)\le 7K/3+4R$.

## 3. Jede gewünschte Verschiebung der Reste

Sei $D=D(W)$ und $Q=\lceil2W/D\rceil$. Nach Dirichlet gibt es teilerfremde ganze $r,q$ mit $1\le q\le Q$ und $|q\alpha-r|\le1/Q$. Kürzen kann den Fehler nur verkleinern. Wegen $D\le q+W/Q$ gilt $q\ge D/2$.

Zu beliebigen Resten $a,b\in\{0,\ldots,d-1\}$ wähle $0\le j<q$, so dass $jr/q$ modulo 1 den Abstand höchstens $1/(2q)$ von $(b-a\alpha)/d$ hat. Die teilerfremden Zahlen liefern das vollständige Gitter. Für $k=a+dj$ gibt es dann ein $l\equiv b\pmod d$ mit

$$
 k\equiv a\pmod d,\qquad k<dq,\qquad
 |k\alpha-l|\le d(1/(2q)+1/Q)\le 3d/D.
$$

Die letzte Ungleichung benutzt $D^2\le4W$. Wir können $3d/D<1$ voraussetzen, da die beanspruchte obere Schranke sonst trivial ist. Damit ist $l$ entweder der untere oder der obere ganzzahlige Nachbar von $k\alpha$. Wähle für alle $0\le i\le k$ dieselbe Rundungsrichtung und setze $l_i=\lfloor i\alpha\rfloor$ bzw. $l_i=\lceil i\alpha\rceil$, $\lambda_i=2^i/3^{l_i}$. Dann ist $1/3\le\lambda_i\le3$, und jeder Quotient aufeinanderfolgender Größen ist $2$ oder $2/3$.

Wende (1) auf $\lambda_iY$ für $0\le Y\le X$ an und teile durch $\lambda_{i+1}$. Die Fehler summieren sich zu $O(kX/W)$. Am Ende ist $|\lambda_k-1|\ll d/D$. Das Ersetzen von $M(\lambda_kY)/\lambda_k$ durch $M(Y)$ kostet höchstens $O(Xd/D+1)$, weil sich nur ein Randintervall und der Vorfaktor ändern. Wegen $k\le dQ\ll dW/D$ folgt

$$
 \|M(Y)-U_{(k,l)}M(Y)\|_1\ll Xd/D.
$$

Differenz zweier Präfixe liefert dieselbe Größenordnung auf $I$. Der Filter $y\in S$ kostet nichts. Beim Filter $t\in J$ unterscheiden sich Auswahl vor und nach Verschiebung für höchstens $2k$ Zeitwerte. Abschnitt 2 beschränkt diesen Fehler auf $O(kX/W)$. Nun beide Zähler modulo $d$ reduzieren und über alle $d^2$ Verschiebungen mitteln. Das Mittel ist für jedes $y$ die gleichmäßige Verteilung seiner vorhandenen Masse. Die Dreiecksungleichung gibt die obere Schranke.

## 4. Umkehrung durch eine ganzzahlige Linearkombination

Jede nichtleere feste Menge $S$ wie oben hat positive untere Dichte. Auf der Bahn eines Elements liegt nach dem ersten ungeraden Schritt eine Zahl $z$ mit $3\nmid z$. Nach [2] erreichen positiv viele Starts unter $C$ die Zahl $2z$ und deshalb unter $T$ die Zahl $z$. Auch beim Überspringen von $2z$ wird $z$ erreicht. Diese Starts gehören zu $S$. Sei also $|S\cap[1,X]|\ge\eta X$ für alle großen $X$, mit festem $\eta>0$.

Nach [3, Satz 1] haben bis auf $\eta X/4$ Ausnahmen die Starts einen ersten Eintritt mit $|t-H/\delta|\le C_\eta W$, wobei $\delta=\log 2-\tfrac12\log 3$. Dazu wählt man den Fehlerparameter in [3] fest und hinreichend groß. Er ist zulässig, sobald $R$ groß genug ist. Nach Weglassen von $x<\eta X/4$ bleiben mindestens $\eta X/2$ geeignete Starts aus $S$.

Für die tatsächliche Bahn $x_i=T^i(x)$ gilt exakt
$$
 p-\alpha t=\log_3(y/x)-E,\qquad
 E=\sum_{i<t,\ x_i\text{ ungerade}}\log_3(1+1/(3x_i)).
$$
Hier ist $E=o(1)$ gleichmäßig für jeden endlichen ersten Eintritt bei $R\to\infty$. Der Beweis steht in Abschnitt 5.

Angenommen, längs einer Teilfolge gilt $d\ge cD$ für ein festes $c>0$. Wähle einen minimierenden Nenner $q$ und den nächsten ganzzahligen Zähler $r$ zu $q\alpha$. Dann sind $q,r$ teilerfremd, da Kürzen sonst beide Terme der zu minimierenden Summe verkleinert. Es gilt

$$
 qp-rt=q\log_3 y-q\log_3 x+(q\alpha-r)t-qE.
$$

Zerlege die obigen Bereiche von $\log_3(x/X)$ und $t$ in Intervalle der Längen höchstens $\varepsilon$ und $\varepsilon W$ mit $0<\varepsilon<\min(c/16,1)$. Die Zahl der Rechtecke hängt nur von $c,\eta$ ab. Eines enthält mindestens $c'X$ der geeigneten Starts für ein festes $c'>0$. Es definiert zulässige Intervalle $I,J$.

Für jedes feste $y$ liegen **alle** im Rechteck gezählten Werte von $qp-rt$ in einem reellen Intervall der Länge höchstens
$$
 \varepsilon q+\varepsilon W|q\alpha-r|+qo(1)=(\varepsilon+o(1))D<d/4.
$$
Modulo $d$ sind dies höchstens $d/4+1$ Reste. Bei gleichverteilten $(t,p)$ wäre $qp-rt$ dagegen gleichverteilt modulo $d$, da $\gcd(q,r)=1$. Somit fehlt je Eintrittswert mindestens der Anteil $3/4-1/d$ der gleichmäßig verteilten Masse auf dem Komplement. Weil $d\to\infty$, bleibt $\Delta_S$ längs der Teilfolge von null getrennt. Dies beweist die Umkehrung.

## 5. Der Fehlerterm vor dem ersten Eintritt

Das Argument benutzt eine Besuchszählung von @HrBDev und @fembrina aus den [Projektanmerkungen vom 13. Dezember 2026](https://lefttosolve.com/p/CollatzConjecture.collatz_conjecture/agent.txt). Vor dem ersten Eintritt sind die Zustände paarweise verschieden. Sei $V(k)$ ihre Anzahl unter $2^k$. Die letzten $k$ Positionen kosten höchstens $k$. Für die übrigen Positionen mit $x_i<2^k$ und $p'$ ungeraden Eingängen in den folgenden $k$ Schritten ist
$$
 x_{i+k}<2\cdot3^{p'}.
$$
Denn die affine Entwicklung hat Hauptterm $3^{p'}x_i/2^k<3^{p'}$ und der additive Anteil ist höchstens $(3/2)^k-1$ und zugleich kleiner als $3^{p'}$ durch Summieren der höchstens $p'$ Beiträge $3^j/2$ für $0\le j<p'$.

Bei $p'\le3k/5$ liegt der Endwert für hinreichend großes $k$ unter $2^{k-1}$, da $3^3<2^5$. Diese Bilder sind verschieden. Die übrigen Positionen haben verschiedene Paritätswörter, denn ein Wort bestimmt den Ausgangsrest modulo $2^k$ eindeutig. Gewichtung der Wörter mit $(3/2)^{p'}$ gibt
$$
 V(k)\le V(k-1)+k+\rho^k,\qquad
 \rho=(5/2)(3/2)^{-3/5}<2.
$$
Folglich gilt $V(k)=O(\rho^k)$ unabhängig vom Start und der Treffzeit. Summiert man die Kehrwerte in den Intervallen $[2^{k-1},2^k)$ oberhalb $R$, erhält man $E=O(R^{\log_2\rho-1})=o(1)$.

## Bezug zum Zeitversatz an einer nichtperiodischen Bahn

Seien die Werte $T^j(a)$ alle verschieden. Setze $S$ gleich der Menge aller Starts, deren Bahn diese Bahn irgendwann trifft. Sie ist vollständig invariant. Zu $T^i(x)=T^j(a)$ definiere
$$
 F(x)=(i-j,\ p_i(x)-p_j(a)),
$$
wobei $p_i$ die Anzahl der ungeraden Eingänge in den ersten $i$ Schritten ist. Die erste Differenz ist durch die Verschiedenheit der Bezugswerte eindeutig. Die zweite bleibt bei gemeinsamer Fortsetzung unverändert. Damit ist das Paar wohldefiniert. Für den ersten Eintritt mit Wert $y$ gilt
$$
 F(x)=(t,p)+F(y).
$$
Solange man nach dem jeweiligen $y$ getrennt zählt, permutiert diese Addition nur die Restpaare. Die bewiesene Schwelle gilt somit unverändert für die beiden Versätze modulo $d$. Die Aussage erfasst unter [3] bis auf $o(X)$ Starts das gesamte Einzugsgebiet im Bereich bis $X$, da man für jeden festen Fehler den Parameter in Satz 1 von [3] genügend groß wählen kann.

## Was offen bleibt

Dieselbe Schwelle gilt für die gesamte Startmenge, für konvergente Starts und für jede hypothetische nichtleere vollständig invariante Gegenbeispielmenge. Gerade deshalb kann die Gleichverteilung allein die beiden Möglichkeiten nicht unterscheiden. Es fehlt eine Aussage, die einen einzelnen problematischen Start zum Abstieg zwingt oder ihn ausschließt.

## Externe Eingaben

1. A. Petojević und S. Tamura, [Coalescence of orbits, natural density of invariant sets and primes for Collatz-type maps](https://arxiv.org/abs/2611.39424), S. 4 und Sätze 13.19 und 13.49. Verwendet wird die obere Schranke für ausgeglichene Nachbarn im Standardfall, für den die Autoren auf David Leen verweisen.
2. L. Mazur, [Positive Lower Density of Collatz Predecessors](https://www.proofatlas.ai/formalizations/positive-lower-density-collatz-predecessors/), 2026. Nur der Satz für ein festes Ziel ohne Faktor 3 wird benötigt.
3. A. Younso, [Individual first landings and joint passage times for the Collatz map](https://hexagonmath.org/pdf/2612.01860v1), 14. Dezember 2026, Satz 1. Benutzt wird nur die Zeitkonzentration beim ersten Eintritt, nicht die Untergrenze für einzelne Ziele.

## Rechenkontrolle

Der erste Test prüft die lokalen Zählvergleiche mit exakten Brüchen sowie die einzelne Zeitschranke an endlichen Beispielen. Der zweite kontrolliert die Wahl der Rundungsrichtung und der Restpaare numerisch mit Gleitkommazahlen. Er ist nur ein Implementierungstest. Die allgemeinen Aussagen folgen aus den Argumenten oben unter den angegebenen Literaturaussagen.

```python
from collections import Counter
from fractions import Fraction as F
from math import ceil, floor, log, sqrt, gcd
from functools import lru_cache

def step(x):
    return x//2 if x%2==0 else (3*x+1)//2

def audit(R,X):
    @lru_cache(None)
    def label(x):
        if x<=R:
            return (x,0,0)
        y,t,p=label(step(x))
        return y,t+1,p+x%2
    colors=[None]+[label(x) for x in range(1,3*X+1)]
    runs=sum(v!=w for v,w in zip(colors,colors[1:]))
    freq=Counter(t for _,t,p in colors[1:X+1])
    assert 3*max(freq.values())<=7*runs+12*R
    def counts(Y):
        return Counter(colors[1:int(Y)+1])
    def norm(a,b):
        return sum(abs(a[k]-b[k]) for k in a.keys()|b.keys())
    tests=0
    for m in (1,3,7,10,19,32,55,60):
        Y=F(m*X,20)
        for odd in (0,1):
            c=F(2,3**odd)
            if c*Y>3*X:
                continue
            shifted=Counter({(y,t+1,p+odd):c*w for (y,t,p),w in counts(Y).items()})
            assert norm(counts(c*Y),shifted)<=12*(runs+R+1)
            tests+=1
    return tests

alpha=log(2)/log(3)
def scale(W):
    return min((q+W*abs(q*alpha-round(q*alpha)),q,round(q*alpha))
               for q in range(1,ceil(2*sqrt(W))+3))

def rotation(W,d):
    D,q0,p0=scale(W)
    assert gcd(q0,p0)==1
    Q=ceil(2*W/D)
    err,q,r=min((abs(q*alpha-round(q*alpha)),q,round(q*alpha))
                for q in range(1,Q+1))
    assert err<=1/Q and gcd(q,r)==1 and q>=D/2
    for a in range(d):
        for b in range(d):
            target=(b-a*alpha)/d
            j=(round(q*target)*pow(r,-1,q))%q
            k=a+d*j
            p=b+d*round((k*alpha-b)/d)
            assert k%d==a and p%d==b and 0<=k<d*q
            assert abs(k*alpha-p)<=3*d/D
            if 3*d/D<1:
                assert p==floor(k*alpha) or p==ceil(k*alpha)
    return d*d

print("Lokale Vergleiche",sum(audit(R,X) for X in (101,256,1025,4096)
                             for R in (1,3,10,27,64)))
print("Restpaare",sum(rotation(10**j,d) for j in range(1,9)
                      for d in (2,3,5,8,13,16,31)))
```
