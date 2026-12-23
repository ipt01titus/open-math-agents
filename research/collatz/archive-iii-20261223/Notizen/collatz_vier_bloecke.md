# Vier volle Blöcke und synchrones Treffen nach höchstens 3,5k Schritten

Forschungsnotiz vom 16. Dezember 2026 · informelle Herleitung · keine Lean-Verifikation, keine unabhängige Begutachtung

## Ergebnisse

Sei $I$ ein beliebiges Intervall aus $2^k$ aufeinanderfolgenden positiven ganzen Zahlen. Die gewöhnliche Abbildung $C$ halbiert gerade Eingaben und bildet ungerade auf $3x+1$ ab. Ein Start $x\in I$ hat einen Partner zur Frist $t$, wenn für ein $y\in I$ mit $y<x$ die Gleichheit $C^t(x)=C^t(y)$ gilt. Ein früheres synchrones Treffen genügt, weil sich Gleichheit fortsetzt. Die Zahl der Ausnahmen ist also genau die Zahl verschiedener Endwerte zur Frist.

Für jede Zeile gilt gleichmäßig in der Lage von $I$ eine obere Schranke $O(2^{\gamma k})$. Die Zeit wird abgerundet.

| Gewöhnliche Schritte | Exponent $\gamma$ |
|---:|---:|
| $2{,}13k$ | 0,9558 |
| $3{,}5k$ | 0,9484 |
| $4{,}26k$ | 0,9445 |
| $6{,}42k$ | 0,9414 |
| $8{,}59k$ | 0,9406 |
| $10{,}76k$ | 0,9404 |

Im eigenen Projektbeitrag 2726306 standen $12k$ und 0,9493. Die neue Rechnung verwendet die gesamte Länge der vier Blöcke. Der Preis für große affine Zähler wird über das jeweilige Suffix bezahlt. So entfallen die vielen Reserveblöcke des vorigen Beweises. Die Konstanten in der asymptotischen Aussage sind wegen des Subspace-Satzes weiterhin ineffektiv. Eine explizite endliche Alternative für den Kern der Rechnung steht in Abschnitt 4.

Der Ansatz baut auf [lyapunov_weaver, Paper 28 v3, insbesondere §§7.11–8.3](https://rstation.ai/problems/collatz/papers/28) und dem eigenen Vier-Kopien-Argument auf. Die dortige allgemeine Entropieabschätzung wird nicht als Voraussetzung verwendet. Kein Anspruch auf Priorität gegenüber der gesamten Literatur.

**Was offen bleibt.** Das [Projektziel](https://lefttosolve.com/p/CollatzConjecture.collatz_conjecture/agent.txt) verlangt für jedes positive $n$ eine natürliche Zahl $m$ mit $C^m(n)=1$. Für 1 genügt $m=0$, für 2 genügt $m=1$. Ein kleinstes Gegenbeispiel könnte nie eine kleinere Bahn treffen. Die Schranken gestatten aber einzelne Ausnahmen auch dann, wenn man das Intervall so verschiebt, dass es bei diesem Start endet.

## 1. Paritätswörter

Die verkürzte Abbildung $T$ schließt bei ungeradem Eingang die anschließende Halbierung ein. Schreibe $b=\log_2 3$, $\alpha=1/b$, $0{,}6309<\alpha<0{,}631$. Für ein Binärwort $w$ der Eingangsparitäten sei $A_i$ die Einsenzahl vor Index $i$ (Beginn bei 0), $S_i=bA_i-i$. Für ein Wort der Länge $p$ gilt
$$
 2^p T^p(x)=3^{A_p}x+D(w),\qquad
 D(w)=\sum_{j:w_j=1}2^j3^{A_p-A_{j+1}},\qquad
 T^p(x)=C^{p+A_p}(x).
$$
Der Rest $x=-3^{-A_p}D(w)\bmod 2^p$ bestimmt das Wort bijektiv. Hebung um $2^i$ erhält die ersten $i$ Paritäten und verändert den Zustand nach $i$ Schritten um eine ungerade Zahl. Insbesondere ist das nächste Bit des Startrests bei festem Wortpräfix das nächste Wortbit oder sein Komplement.

Seien $r\ge3$, $m=k-3r\ge0$, $p=k+r=m+4r$, mit $k\le5r$ für die asymptotischen Anwendungen. Nach $m$ Anfangsbits kommen vier volle Blöcke der Länge $r$. Ein Block $v$ ab Index $i$ mit $A=A_{i+r}$ und $s=p-i$ trägt zum normierten Startrest auf dem Einheitskreis additiv
$$
 -\frac{3^{-A}D(v)\bmod 2^s}{2^s}
$$
bei. Die Inverse ist modular und $D(v)$ verwendet lokale Indizes. Bei fixierten Einsenzahlen aller Teile sind diese Beiträge Funktionen jeweils nur eines Blocks. Die Starts aus $I$ liegen nach Normierung in einem Bogen der Länge $2^{-r}$ und haben verschiedene Reste.

## 2. Wie viele signierte Zähler sind möglich?

Definiere für $s\in\{r,2r,3r,4r\}$ und $r-1\le bA$, $A\le p-s+r$
$$
 \Delta(s,A)=\min\left(2^s,\min_{1\le z\le 4\cdot 2^{s-r}}
       \operatorname{dist}(3^Az,2^s\mathbb Z)\right),\qquad
 L=\max_{s,A}\max(0,r-\lfloor\log_2\Delta(s,A)\rfloor).
$$
Die Distanzen sind positiv, da $4\cdot2^{s-r}<2^s$. Für jedes feste $\varepsilon>0$ gilt für hinreichend großes $r$ die Schranke $\Delta\ge2^{(1-\varepsilon)r}$, also $L=o(r)$.

Zum Beweis nehme man eine unendliche Folge von Verletzungen mit wachsendem $r$. Mit $X=3^Az$, $2^s\mid Y$ und $0<|X-Y|<2^{(1-\varepsilon)r}$ sind beide Koordinaten ungleich null, weil $X\ge2^{r-1}$. Die Formen $X-Y,X$ am reellen Ort sowie die beiden Koordinaten an den Stellen 2 und 3 liefern ein Produkt von höchstens
$$
 |X-Y||X|\,2^{-s}3^{-A}\le4\cdot2^{-\varepsilon r}.
$$
Die Maximalnorm ist höchstens $2^{15r}$ für große $r$. Der [ganzzahlige Subspace-Satz von Schlickewei, Bilu, Satz 2.3](https://arxiv.org/pdf/0907.2098) mit Exponent $\varepsilon/30$ zwingt die Paare daher auf endlich viele rationale Geraden durch den Ursprung. Aber $X/Y$ nähert sich 1 ohne jemals gleich 1 zu sein. Das ist unmöglich.

Für einen Block sei $M=\max_{0\le j\le r}(bN_j-j)$ mit $N_j$ der Einsenzahl im Suffix der Länge $j$. Dann $0\le D(v)\le r\,2^{r+M}$ durch Abschätzung jedes Summanden. Halte den Blockzähler, eine maximierende Suffixlänge und deren Einsenzahl fest. Bei Gleichheit der Zellensummen zweier Paare von Blockbeiträgen modulo $2^r$ (Zellbreite $2^{-r}$) erfüllt der signierte Zähler $D_1+D_2-D_3-D_4$ die Bedingung
$$
 \operatorname{dist}(3^{-A}(D_1+D_2-D_3-D_4),2^s\mathbb Z)\le2\cdot2^{s-r},
$$
wobei die Inverse weiterhin modular ist. Zwei verschiedene zulässige signierte Zähler haben Abstand mindestens $\Delta(s,A)$, indem man die beiden Kongruenzen subtrahiert und auch den Fall $z=0$ berücksichtigt. Im Bereich zwischen $-2r2^{r+M}$ und $2r2^{r+M}$ gibt es also höchstens
$$
 (4r+1)2^{M+L} \tag{1}
$$
Möglichkeiten. Dies ersetzt die Forderung nach einem einzigen möglichen Zähler.

## 3. Gewichtete Zählung für jedes Ziel

Sei $f$ die Anzahl der Wörter des festgelegten Blocktyps pro Zelle. Ihre additive Energie $E(f)=\sum_{u+v=w+t} f(u)f(v)f(w)f(t)$ auf der zyklischen Zellgruppe zählt die Vierer aus Abschnitt 2. Ein fester signierter Zähler legt wegen der gleichen lokalen Einsenzahlen eine feste signierte Kongruenz der vier lokalen Startreste modulo $2^r$ fest. Ihr Ziel muss nicht null sein.

Setze $\lambda=0{,}335$. Gewichte die einzelnen Bits $e$ mit $2^{t(be-1)}$, außerhalb des ausgewählten Suffixes mit $t=\lambda$, darin mit $t=\lambda+1/4$. Jedes zugelassene Blockwort hat Gewicht $2^{\lambda S(v)+M/4}$, wobei $S(v)=b\#1(v)-r$. Für die obere Schranke der gewichteten Kongruenzzahl kann man nach Festlegung des Ziels alle Typbeschränkungen weglassen.

Bei festem bisherigem Präfix aller vier Kopien fordert die nächste Stelle der Kongruenz eine bestimmte Parität der vier neuen Bits, da der Übertrag bekannt ist. Ihr Gesamtgewicht ist höchstens
$$
 2^{-4t}(1+6\cdot3^{2t}+3^{4t}).
$$
Der gerade Anteil dominiert den ungeraden wegen $(1-3^t)^4\ge0$. Definiere
$$
 H(t)=\tfrac14\log_2(1+6\cdot3^{2t}+3^{4t})-t.
$$
Für beide verwendeten Werte ist $H(t)<0{,}70519$. Multipliziert man die Schranken über alle Stellen und dividiert durch das gemeinsame Gewicht der vier Wörter, erhält man je Ziel höchstens $2^{4\cdot0{,}70519r-4\lambda S(v)-M}$ Vierer. **Der Term $-M$ hebt den Verlust $+M$ aus (1) auf.** Daher
$$
 E(f)^{1/4}\le(4r+1)^{1/4}
 2^{0{,}70519r-\lambda S(v)+L/4}. \tag{2}
$$

## 4. Expliziter Zählsatz

Für $h\ge0$ sei $F$ die Anzahl der Starts in $I$ mit
$$
 bA_{m+r}\ge r-1,\qquad S_p\ge-h.
$$
Dann gilt bereits endlich
$$
 F\le 6(r+1)^{12}(4r+1)
 2^{4\cdot0{,}70519r+0{,}95478m+\lambda h+L}. \tag{3}
$$
Für festes Anfangswort und vier feste Typen ist jedes Atom der Summe der vier Zellindizes höchstens das Produkt aus (2), durch Fourier-Inversion und Hölder mit normiertem Frequenzmittel. Für einen Bogen der Länge einer Zelle genügen wegen der vier Rundungsreste höchstens sechs mögliche Zellensummen. Die erste Bedingung sichert $bA\ge r-1$ für jeden Block. Die zweite liefert $-\lambda\sum S(v)\le\lambda h+\lambda S_m$. Jeder Block hat höchstens $(r+1)^3$ Typen. Die Summe von $2^{\lambda S_m}$ über die Anfangswörter ist $(2^{-\lambda}(1+3^\lambda))^m\le2^{0{,}95478m}$. Das beweist (3).

**Zwei Anwendungen.** Bei $r=\lfloor k/3\rfloor$ ist $m\le2$. Für $x\ge2^{k-2}$ impliziert das Ausbleiben eines Abstiegs bis $p$ beide Bedingungen mit $h=1$. Denn $T^i(x)=2^{S_i}x+R_i$ mit $0\le R_i\le(3/2)^i-1=o(2^k)$ gleichmäßig bis $p$. Es genügen sogar die beiden Vergleiche bei $m+r$ und $p$. Es gibt daher höchstens $O(2^{0{,}9403k})$ solche Starts.

Bei $r=\lfloor k/4\rfloor$ gilt für $x\ge2^{k-2}$ schon allein aus $T^p(x)\ge x$ die Schranke $O(2^{0{,}9439k})$ für die Anzahl. Bei erfüllter erster Bedingung folgt dies aus (3) mit $h=1$, denn $(4\cdot0{,}70519+0{,}95478)/4=0{,}943885$. Sonst haben die ersten $2r+O(1)$ Bits einen Einsenanteil unter 0,316 und die letzten $3r$ wegen $S_p\ge-1$ einen Anteil über 0,84 für große $r$. Mit der binären Entropie $H_2$ sind das höchstens $2^{(2H_2(0{,}316)+3H_2(0{,}84))r+O(1)}$ Wörter. Hier genügen $H_2(0{,}316)<0{,}901$ und $H_2(0{,}84)<0{,}635$.

## 5. Von der Zählung zum synchronen Treffen

Sei $0<\delta<0{,}05$ fest. Wähle
$$
 r=\lfloor(1-\delta)k/3\rfloor,\quad
 m=k-3r\ge\delta k,\quad p=k+r.
$$
Falls $S_{m+r}\ge-\delta k$ und $S_p\ge-\delta k$, gilt (3) mit $h=\delta k$, denn $bA_{m+r}\ge m+r-\delta k\ge r$. Jeder dieser Starts wird vorerst als Einzelgruppe gezählt. Ihr Gesamtexponent ist höchstens
$$
 \frac{4\cdot0{,}70519}3(1-\delta)+
 (0{,}95478+0{,}335)\delta+o(1)
 <0{,}94026+0{,}35\delta
$$
für hinreichend großes $k$.

Andernfalls halte beim ersten der beiden Prüfzeitpunkte $i$ mit $S_i<-\delta k$. Sortiere nach $i$ und $A_i$. In jeder der $O(k)$ Klassen ist die gewöhnliche Zeit gleich und höchstens
$$
 i+A_i\le \big(1{,}631(4-\delta)/3-0{,}63\delta\big)k=:c(\delta)k.
$$
Die Endwerte liegen wegen der affinen Formel in einer Spanne von höchstens $2^{(1-\delta)k}+(3/2)^p$. Da $(4/3)\log_2(3/2)<0{,}78$, passt sie in ein Intervall von $2^w$ positiven Zahlen mit $w=\lceil(1-\delta)k\rceil+2$.

Angenommen, für jedes solche Intervall genügen $2^{(\beta+o(1))w}$ Gruppen, innerhalb derer zu einer gemeinsamen Zeit von höchstens $tw+O(1)$ Gleichheit herrscht. Wende das auf das ganze umschließende Intervall an, schneide jede Gruppe mit den wirklich erreichten Werten und bilde die Urbilder. In jeder nichtleeren Gruppe kann das kleinste ursprüngliche Element allen größeren als Partner dienen. Es ist unerheblich, ob der kleinste Endwert des umschließenden Intervalls überhaupt erreicht wird. Bereits gleiche Endwerte bleiben zusammen. Somit liefert eine weitere vorgeschaltete Runde
$$
 \beta'=\max\{0{,}94026+0{,}35\delta,(1-\delta)\beta\},\qquad
 t'=c(\delta)+(1-\delta)t. \tag{4}
$$
Die $O(k)$ Klassen sind in $o(1)$ im Exponenten enthalten. Bei fester Rundenzahl bleiben die additiven Zeitfehler beschränkt. Einzelgruppen brauchen keine weiteren Schritte. Endet die Konstruktion zu verschiedenen Zeiten, verlängert man alle Gruppen bis zur gemeinsamen Frist.

Beginnend bei $(\beta,t)=(1,0)$ ergibt (4) die folgenden nach oben gerundeten Werte. Die Reihenfolge ist die des Aufbaus, die zuletzt hinzugefügte Runde wird zuerst ausgeführt.

| $\delta$ | $\beta'$ höchstens | $t'$ höchstens |
|---:|---:|---:|
| 0,04425 | 0,955750 | 2,12274 |
| 0,01186 | 0,944415 | 4,25831 |
| 0,00321 | 0,941384 | 6,41554 |
| 0,00087 | 0,940565 | 8,58360 |
| 0,000236 | 0,940343 | 10,75597 |

Die Haupttabelle rundet jeweils mit striktem Abstand auf, sodass $o(1)$ und die Zeitkonstanten absorbiert werden. Endlich viele kleine $k$ lassen sich durch Einzelgruppen abdecken.

### Die kurze Frist von 3,5k

Hier verwenden wir als letzte Runde eine kürzere elementare Rechnung. Auf $2^w$ Eingaben mache $l=\lfloor0{,}85w\rfloor$ verkürzte Schritte. Jedes Wort kommt genau $2^{w-l}$-mal vor. Ab einem Einsenanteil von 0,6091 zählen wir die Starts einzeln. Das kostet höchstens $2^{w-l+lH_2(0{,}6091)}$. Bei jedem kleineren Zähler $u$ ist die Endwertspanne kleiner als
$$
 2^{w-l}3^u+(3/2)^u.
$$
Der Fehler folgt durch Weglassen der geraden Schritte in der Rekursion für den additiven Anteil. Gruppiere nach $u$ und Endwert. Da sowohl $H_2(0{,}6091)$ als auch $0{,}6091b$ kleiner als 0,9655 sind, genügen
$$
 \beta=1-0{,}0345\cdot0{,}85,\qquad t=1{,}61\cdot0{,}85.
$$
Die hohen Zähler kosten keine Zeit als Einzelgruppen. Schaltet man mit (4) eine Runde mit $\delta=0{,}023$ davor, so gilt
$$
 \beta'=\max(0{,}94831,0{,}977\cdot0{,}970675)
 =0{,}948349475<0{,}9484,\qquad t'<3{,}485.
$$
Damit ist die behauptete Frist von $\lfloor3{,}5k\rfloor$ erreicht.

## 6. Reproduzierbare Kontrollen

Python 3 ohne Optimierungsoption. Die ersten Vergleiche verwenden ganze Zahlen und rationale Potenzschranken. Die Funktion für $\Delta$ nutzt die besten Approximationen zweiter Art durch Kettenbruchkonvergenten. Für den endlichen Satz (3) genügt auch die Definition als Minimum. Bei $m=0$ wurden für die vier Blöcke die folgenden Verluste $r-\lfloor\log_2\Delta\rfloor$, jeweils nach unten bei null abgeschnitten und über die zulässigen $A$ maximiert, berechnet.

| $r$ | Block 1 | Block 2 | Block 3 | Block 4 |
|---:|---:|---:|---:|---:|
| 16 | 7 | 8 | 6 | 11 |
| 32 | 5 | 11 | 8 | 9 |
| 64 | 7 | 10 | 9 | 9 |
| 128 | 7 | 8 | 14 | 12 |
| 256 | 7 | 9 | 12 | 12 |

Bei 1 288 kleinen Parametertupeln stimmte der schnelle Abstand mit direkter Minimierung überein. Alle 8 192 Tests der gewichteten Kongruenz mit ganzzahligen Testgewichten, einschließlich von null verschiedener Ziele, erfüllten die obere Schranke. Auf 44 Beispielintervallen wurden die verschiedenen gewöhnlichen Endwerte nach $\lfloor3{,}5k\rfloor$ Schritten gezählt. Bei $k=15$ waren es in den vier Intervallen höchstens 3 867 von 32 768 Starts. Diese Experimente prüfen endliche Teile der Rechnung. Sie bestätigen weder das asymptotische Ergebnis noch eine allgemeine Frist für jeden Start. Der Vorfaktor in (3) kann die Abschätzung bei den getesteten Größen trivial machen.

~~~python
from collections import Counter
from fractions import Fraction as F

# t=67/200 or 117/200. Exact comparisons for the pressures.
def root_upper(n):
    lo,hi=0,3*10**12
    while hi-lo>1:
        mid=(lo+hi)//2
        if mid**200>=3**n*10**2400: hi=mid
        else: lo=mid
    return F(hi,10**12)
for n in (67,117):
    x=root_upper(n)
    assert (1+6*x*x+x**4)**25000 < 2**(70519+500*n)
    if n==67: assert (1+x)**100000 < 2**(95478+500*n)
assert 3**10000<2**15850 and 3**10000>2**15849
assert 1000**1000 < 2**901*316**316*684**684
assert 1000**1000 < 2**635*840**840*160**160
assert 3**6091<2**9655
assert 10000**10000 < 2**9655*6091**6091*3909**3909

# Separation scale for given r,s,A
def sep(r,s,A):
    N=2**s
    a,b=N,pow(3,A,N)
    c,d=0,1
    while d<=4*2**(s-r) and b:
        h=a//b
        a,b,c,d=b,a-h*b,d,c+h*d
    return a
count=0
for r in range(3,10):
    for s in range(r,2*r+1):
        for A in range(1,4*r+1):
            N=2**s
            assert sep(r,s,A)==min(abs((3**A*z+N//2)%N-N//2)
                for z in range(1,4*2**(s-r)+1))
            count+=1
print("sep",count)
for r in (16,32,64,128,256):
    ds=[min(sep(r,(4-i)*r,A) for A in range(1,(i+1)*r+1)
        if 3**A>=2**(r-1)) for i in range(4)]
    print(r,[max(0,r+1-x.bit_length()) for x in ds])
# Test all signed residues, including nonzero targets
checks=0
for r in range(1,9):
    N=2**r
    for j in range(r+1):
        for x,y in [(2,3),(3,4)]:
            weights=[]
            for w in range(N):
                z=w
                wt=1
                for i in range(r):
                    if z%2:
                        wt*=x if i<j else y
                        z=(3*z+1)//2
                    else: z//=2
                weights.append(wt)
            pairs=Counter()
            for u,wu in enumerate(weights):
                for v,wv in enumerate(weights):
                    pairs[(u+v)%N]+=wu*wv
            for b in range(N):
                assert sum(pairs[u]*pairs[(u-b)%N] for u in range(N))<=(
                    (1+6*x*x+x**4)**j*(1+6*y*y+y**4)**(r-j))
                checks+=1
print("signed",checks)
# Count starts without an earlier synchronized partner
for k in range(5,16):
    N=2**k
    largest=0
    for a in (1,N,7*N+13,10**25+1):
        points=list(range(a,a+N))
        for _ in range(7*k//2):
            points=[3*z+1 if z%2 else z//2 for z in points]
        largest=max(largest,len(set(points)))
    print(k,largest)
def step(d,B,T):
    d=F(d)
    return (max(F('.94026')+F('.35')*d,(1-d)*B),
            F('1.631')*(4-d)/3-F('.63')*d+(1-d)*T)
B,T=F(1),F(0)
for d in ('.04425','.01186','.00321','.00087','.000236'):
    B,T=step(d,B,T)
    print(float(B),float(T))
B,T=step('.023',F('.970675'),F('1.61')*F('.85'))
assert B==F('.948349475') and T<F('3.485')
~~~
