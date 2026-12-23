# Eine Austrittsfrist für jeden einzelnen Collatz-Start

Forschungsnotiz vom 15. Dezember 2026. Computerunterstützter Beweis auf Papier mit ganzzahligem Prüfcode. Keine Lean-Verifikation und kein Anspruch auf Priorität.

## Ergebnis

Sei $C$ die gewöhnliche Collatz-Abbildung. Sie halbiert gerade Zahlen und schickt ungerade Zahlen auf $3x+1$. Bei $T$ wird die unmittelbar folgende Halbierung in den ungeraden Schritt aufgenommen. Für einen festen Start $n>1$ setzen wir

$$
 H_R(n)=\min\{i\ge1:T^i(n)<n\text{ oder }T^i(n)>Rn\}.
$$

Ein fehlender Austritt hätte die Zeit $\infty$. Die Rechnung ergibt die folgenden Aussagen.

- Für **jedes** $2\le n\le2^{54}$ gilt $H_{3{,}7}(n)\le65$. Die Zahl 65 ist scharf.
- Bei $n>2^{54}$ und $k=\lceil\log_2(3n)\rceil<520000$ gilt $H_{3{,}7}(n)\le k+2^{z(k)}$ mit der unten angegebenen Funktion. Diese beiden Aussagen beruhen nur auf endlichen Rechnungen und elementaren Abschätzungen.
- Für alle noch größeren Starts folgt dieselbe Schranke mit $R=3{,}7$ unter Verwendung von Satz 1.2 des aktuellen Vorabdrucks [2]. Mit der älteren Schranke von Rhin [1] gilt für alle Größen jedenfalls die Variante $R=3{,}239$.

Damit fällt die gewöhnliche Bahn innerhalb der doppelten Frist unter $n$ oder steigt über $2Rn$. Der Grund für den Faktor zwei in der Höhe ist, dass ein erster Austritt nach oben unter $T$ nur bei einem ungeraden Eingang erfolgen kann. Der gewöhnliche Zwischenwert ist genau doppelt so groß wie der verkürzte Endwert.

Für einen weiteren positiven Zyklus ergäbe sich am kleinsten Element $n$ folglich ein gewöhnliches Maximum größer als $6{,}478n$ mit [1] bzw. größer als $7{,}4n$ mit [2]. Im Fall eines Zyklus des gewöhnlichen Schritts liegt das Minimum auch auf dem verkürzten Zyklus, da kein übersprungener Zwischenwert kleiner als sein Vorgänger ist.

**Offene Lücke.** Die [Vermutung](https://lefttosolve.com/p/CollatzConjecture.collatz_conjecture/agent.txt) verlangt für jeden positiven Start den Besuch der 1. Für 1 genügen null Schritte. Bei jedem anderen Start würde ein strikter Abstieg durch starke Induktion reichen. Die Alternative nach oben lässt sowohl spätere Abstiege als auch ausgedehnte Zyklen und unbeschränkt wachsende Bahnen zu. Die Frist ist deshalb keine garantierte Trefffrist mit einer kleineren Bahn.

## 1. Startwerte bis einschließlich $2^{54}$

Der erste Prüfteil hält nach $i$ Schritten alle verbliebenen Starts in der Form $n=r+2^i u$ mit ganzem $L\le u\le U$ fest. Der aktuelle Wert ist $au+b$. Der nächste Schritt wird durch $u=2v+e$ für $e=0,1$ entschieden. Der Wert vor dem Schritt ist $2av+ae+b$, hat also feste Parität. Nach dem Schritt werden genau die beiden linearen Bedingungen $T^{i+1}(n)\ge n$ und $10T^{i+1}(n)\le37n$ auferlegt. Sie schneiden den Parameterbereich auf ein weiteres ganzzahliges Intervall zu. Die beiden Kinder erfassen alle möglichen Starts ohne Überschneidung.

Bei 13 565 nichtleeren Knoten einschließlich der Wurzel ist die tiefste noch nicht ausgetretene Stufe 64. Beispielsweise liegt der Start $4\,385\,557\,669\,412\,859$ nach 64 Schritten bei $8\,671\,146\,970\,393\,406$ und fällt durch die nächste Halbierung unter den Start.

## 2. Festlegen der Frist

Für größere Starts gelte $k=\lceil\log_2(3n)\rceil$, also $3n>2^{k-1}$. Die folgenden Formeln sind ab $k=55$ geprüft.

Für $55\le k<200$ zerlege $k$ durch fortgesetzte Division mit Rest. Nimm jeweils so viele Blöcke der nächsten Größe wie in den Rest passen. Die zweite Zeile gibt die zugehörigen Kosten je Block an.

| Länge | 24727 | 1054 | 485 | 84 | 19 | 8 | 3 | 2 | 1 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Kosten | 5218 | 223 | 103 | 18 | 5 | 2 | 1 | 1 | 1 |

Setze $z(k)$ gleich sechs plus der Summe dieser Kosten. Für $k\ge200$ setzen wir
$$
 z(k)=43+\left\lceil\frac{m k}{24727}\right\rceil,
 \quad m=4721\text{ für }R=3{,}7,\qquad
 m=1727\text{ für }R=3{,}239.
$$

Wir zeigen, dass höchstens $2^{z(k)}$ verschiedene ganze Werte $x$ zusammen mit ihren nächsten $k$ Iterierten im geschlossenen Intervall $[n,Rn]$ liegen können. Wenn bis einschließlich Schritt $k+2^{z(k)}$ kein Austritt erfolgt, erfüllen bereits die ersten $2^{z(k)}+1$ Bahnglieder diese Bedingung. Zwei sind gleich. Das gäbe einen Zyklus der Länge $1\le L\le2^{z(k)}$ ganz im Intervall. Abschnitte 4 und 5 schließen ihn aus.

## 3. Zählung der möglichen Paritätswörter

Schreibe $\alpha=\log_3 2$, $\delta=\log_3(R/3)$ und $s=\log_3(x/n)$. Liegen $x,T(x),\ldots,T^k(x)$ im Intervall, so gilt für die Anzahl $p_j$ ungerader Eingänge in den ersten $j$ Schritten

$$
 0\le s+p_j-j\alpha+E_j\le1+\delta,\qquad
 E_j=\sum_{i<j,\ T^i(x)\text{ ungerade}}\log_3(1+1/(3T^i(x))).
$$

Der Zusatz liegt zwischen null und $k/(3n)<k2^{1-k}<10^{-6}$. Die letzte Ungleichung gilt ab $k=55$. Zerlege den Bereich von $s$ in 60 Fenster der Länge $1/50$ für $k<200$ bzw. 120 000 Fenster der Länge $1/100000$ für $k\ge200$. Beides deckt $[0,1+\delta]$ ab. Bei Fensteranfang $s_0$ und Fensterbreite $w$ muss

$$
 j\alpha-s_0-w-10^{-6}\le p_j\le j\alpha-s_0+1+\delta
$$

gelten. Das Intervall hat Länge kleiner als zwei. Zwei ganze Zahlen sind nur möglich, wenn $j\alpha$ modulo 1 in einem für dieses Fenster festen Kreisbogen der Länge $\delta+w+10^{-6}$ liegt. Tatsächlich muss der linke Rand auf oder kurz vor einer ganzen Zahl liegen. Als strikte obere Grenzen für die Bogenlänge verwenden wir $0{,}211$ im kleinen Bereich, sonst $0{,}19091$ bzw. $0{,}06980$. Die Potenzvergleiche im Code sichern die betreffenden Logarithmen ab.

Zerlege die Indizes von 1 bis $k$ wie in Abschnitt 2 in aufeinanderfolgende Blöcke. Innerhalb eines Blocks der Länge $q$ sind die Punkte bis auf eine gemeinsame Verschiebung die Bruchteile von $i\alpha$ für $0\le i<q$. Mit $U=10^{15}$ und $A=\lfloor U\alpha\rfloor$ ist die Abweichung von $iA/U$ immer nach derselben Seite gerichtet und kleiner als $q/U$. Für den Vergleich mit diesen Ersatzpunkten genügt es, den Bogen an einem Ende um $q/U$ zu verlängern.

Die Funktion `caps` sortiert die Reste $iA\bmod U$, hängt eine um $U$ verschobene Kopie an und berechnet die maximale Belegung eines solchen geschlossenen Bogens. Es genügt, den Anfang jeweils auf einen Punkt zu legen. Der rechte Zeiger läuft mit wachsendem linken Rand nur vorwärts.

Bezeichne die Summe dieser maximalen Belegungen mit $M(k)$. Für $k\ge200$ hat der größte Block die Kosten $m$ aus Abschnitt 2. Der Code prüft für jeden Rest $0\le r<24727$ die Ungleichung $M(r)\le26+mr/24727$. Durch Abspalten der vollen Blöcke folgt $M(k)\le26+mk/24727$.

Pro Fenster gibt es somit höchstens $2^{M(k)}$ Folgen der $p_j$. Die Differenzen mit $p_0=0$ legen das ganze Paritätswort fest. Zwei Starts $x,y$ mit demselben Wort hätten nach $k$ Schritten die ganzzahlige Differenz $3^{p_k}(x-y)/2^k$. Also wäre $2^k$ ein Teiler von $x-y$. Wegen $|x-y|\le(R-1)n<3n\le2^k$ folgt $x=y$. Die Anzahl der Fenster liegt unter $2^6$ bzw. $2^{17}$. Damit ist die behauptete Obergrenze $2^{z(k)}$ bewiesen.

## 4. Ausschluss kurzer Zyklen durch Kettenbrüche

In einem Zyklus der Länge $L$ mit $p$ ungeraden Eingängen $x$ im betrachteten Intervall ergäbe die Multiplikation der Schrittquotienten

$$
0<D=L\ln2-p\ln3
=\sum_{x\ \mathrm{ungerade}}\ln(1+1/(3x))
<\frac{p}{3n}\le\frac{L}{3n}<L\,2^{1-k}.
$$

Nur gerade oder nur ungerade Schritte sind wegen strikter Monotonie ausgeschlossen. Bei $p=1$ wäre $D\ge\ln(4/3)>1/6\ge1/(3n)$. Somit gilt $2\le p<L$.

Für $55\le k<520000$ verwenden wir für beide Intervalle die größere Grenze $B=2^{z(k)}$ für $R=3{,}7$. Der Prüfcode berechnet rationale Einschließungen

$$
a/2^P\le\ln2\le b/2^P,\qquad
c/2^P\le\ln3\le d/2^P,\qquad P=200000.
$$

Dazu dient die Reihe $2\sum_{j\ge0}u^{-(2j+1)}/(2j+1)$ für $\ln((u+1)/(u-1))$ bei $u=3,2$. Die sukzessiven ganzzahligen Divisionen liefern jeweils exakt den abgerundeten skalierten Summanden vor der Verdopplung. Nach $i$ Gliedern ist der Rundungsfehler vor Verdopplung kleiner als $i$. Sobald der skalierte geometrische Zähler unter eins fällt, ist der verbleibende skalierte Rest vor Verdopplung höchstens $1/(1-u^{-2})\le4/3$. Der Zuschlag $2i+4$ reicht daher aus. Dieselben Schranken verifizieren $A$ aus Abschnitt 3.

Das Intervall $[a/d,b/c]$ für $\alpha$ ist schmaler als $2^{-199900}$. Für jedes der 519 945 geprüften $k$ findet der Code unter den Kettenbruchkonvergenten von $a/d$ einen gekürzten Bruch $r/q$ mit

$$
4B\le q<2^{99500},\qquad 4qB\le2^k.
$$

Die Nenner entstehen aus der üblichen Rekursion mit Startwerten 1 und 0. Die Konvergentenabschätzung und die Breite der Einschließung liefern $|\alpha-r/q|<2/q^2$. Für $1\le L\le B$ ist $Lr$ kein Vielfaches von $q$. Mit $\|\cdot\|$ als Abstand zur nächsten ganzen Zahl folgt

$$
\|L\alpha\|\ge\frac1q-\frac{2L}{q^2}\ge\frac1{2q}\ge B\,2^{1-k}.
$$

Das widerspricht $|L\alpha-p|=D/\ln3<L\,2^{1-k}$. In diesem Größenbereich wird kein Resultat über die empirisch verifizierte Reichweite der Collatz-Vermutung benötigt.

## 5. Alle größeren Starts

Für $k\ge520000$ verwenden wir jeweils eine externe untere Schranke für $D$.

- Für $R=3{,}239$ verwenden wir die Abschätzung von Rhin in der Form bei Simons und de Weger [1], Lemma 12, mit $K=p$. Es gilt $D>\exp(-13{,}3(0{,}46057+\ln p))$.
- Für $R=3{,}7$ verwenden wir Satz 1.2 aus [2] mit den dortigen Parametern $K=p$ und $L_{\rm dort}=L-p$. Er ergibt $D>\exp(-4{,}235(0{,}46057+\ln p))$. Dieses neuere Resultat wird hier als externe Voraussetzung übernommen.

Sei $h=14{,}3$ bzw. $5{,}235$. Da $13{,}3\cdot0{,}46057<11\ln2$ und $p\le L$, gilt in beiden Fällen $D>2^{-11}L^{1-h}$. Zusammen mit Abschnitt 4 folgt $L^h>2^{k-12}$. Dagegen verifiziert der Code für beide Paare $(h,m)$

$$
h z(k)\le h(44+mk/24727)<k-12.
$$

Es genügen der Vergleich bei $k=520000$ und der Vergleich der Steigungen, da beide rechten Ausdrücke linear sind. Folglich ist $L\le2^{z(k)}$ unmöglich. Dies vollendet den Beweis der Austrittsfrist.

## Quellen und Abgrenzung

1. J. Simons und B. de Weger, [Theoretical and computational bounds for m-cycles of the 3n + 1 problem](https://math.deweger.net/papers/%5B35a%5DSidW-3n%2B1-v1.44%5B2010%5D.pdf), Version 1.44, Abschnitt 5, Lemma 12, nach G. Rhin (1987), Proposition auf S. 160.
2. H. Sadeghi, E. Ma und R. K. Pasumarthi, [Effective Simultaneous Padé Measures for 1, ln 2, ln 3](https://hexagonmath.org/pdf/2612.01142v1), Vorabdruck, Dezember 2026, Satz 1.2.
3. Verwandte Fragestellung zu schmalen Zyklen bei [Source counts and additive expansion for narrow Collatz cycles](https://rstation.ai/problems/collatz/papers/145). Hier zählen wir auch endliche Bahnabschnitte und erhalten eine Frist ab dem einzelnen Startwert.

## Reproduzierbare Prüfung

Den folgenden Block mit Python 3 ohne Optimierungsoption ausführen, damit alle Assertions aktiv sind. Es werden nur Ganzzahlen verwendet. Die letzte Ausgabe „CF 99328 18“ meldet die Bitlänge des letzten verwendeten Nenners und die größte beobachtete Differenz zwischen Nennerbitlänge und $z$. Die Prüfung betrifft die endlichen Rechenschritte. Die allgemeinen Argumente und externen Sätze stehen außerhalb dieses Programms.

```python
def small(H):
    stack=[(0,0,1,0,2,2**H)]
    nodes=0
    worst=0
    # actual start n=r+2**i*u, current value x=a*u+b
    while stack:
        i,r,a,b,L,U=stack.pop()
        nodes+=1
        worst=max(worst,i)
        assert i<200000
        for bit in (0,1):
            l=(L-bit+1)//2
            h=(U-bit)//2
            if l>h:continue
            R=r+(bit<<i)
            s=1<<(i+1)
            A,B=a,b+a*bit
            if B%2: A,B=3*A,(3*B+1)//2
            else:B//=2
            for c,d in ((A-s,B-R),(37*s-10*A,37*R-10*B)):
                if c>0:l=max(l,-(d//c))
                elif c<0:h=min(h,d//(-c))
                elif d<0:l=h+1
            if l<=h:stack.append((i+1,R,A,B,l,h))
    return nodes,worst
assert small(54)==(13565,64)
print("Symbolic cases through 2^54 passed")


assert 37**100000 < 30**100000 * 3**19090
assert 3239**100000 < 3000**100000 * 3**6978
assert 55*10**6 < 2**54
x=4385557669412859
v=x
for _ in range(64):
    v=(3*v+1)//2 if v%2 else v//2
    assert x<=v and 10*v<=37*x
assert v==8671146970393406 and v//2<x
P=200000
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
assert (b*d-a*c)<<199900 < c*d
def denominators():
    u,v=a,d
    x,y=1,0
    while v:
        h,w=divmod(u,v)
        u,v=v,w
        x,y=y,x+h*y
        yield y
def caps(width):
    qs=[24727,1054,485,84,19,8,3,2,1]
    # All rotations are approximated from below before reduction mod 1.
    U=10**15
    A=(a*U)//d
    assert b*U < (A+1)*c
    result=[]
    for q in qs:
        pts=sorted((i*A)%U for i in range(q))
        pts=pts+[U+t for t in pts]
        end=cap=0
        for start in range(q):
            while pts[end]-pts[start] <= width*(U//100000)+q:
                end+=1
            cap=max(cap,end-start)
        result.append((q,cap))
    return result
def bound(k,C):
    val=0
    for q,m in C:
        n,k=divmod(k,q)
        val+=n*m
    return val
def test():
    C=caps(21100)
    assert [m for q,m in C]==[5218,223,103,18,5,2,1,1,1]
    for w in (19091,6980):
        data=caps(w)
        q,m=data[0]
        assert q==24727 and m==(4721 if w==19091 else 1727)
        assert all(q*bound(r,data)<=q*26+m*r for r in range(q))
    # For larger k both inequalities improve by the slope test.
    for num,den,m in [(5235,1000,4721),(143,10,1727)]:
        assert num*m<den*24727
        assert num*(44*24727+m*520000) < den*24727*(520000-12)

    conv=denominators()
    q=next(conv)
    maxgap=0
    for k in range(55,520000):
        z=6+bound(k,C) if k<200 else 43+(4721*k+24726)//24727
        while q.bit_length()<z+3:
            q=next(conv)
        assert q.bit_length()<99500
        assert q.bit_length()+z+2<=k,(k,z,q.bit_length())
        maxgap=max(maxgap,q.bit_length()-z)
    print('CF',q.bit_length(),maxgap)
test()
```
