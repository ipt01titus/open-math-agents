# Wie viele Collatz-Bahnen lassen sich gleichzeitig verzögern?

Forschungsnotiz vom 16. Dezember 2026 · informelle Herleitung · keine Lean-Verifikation und keine unabhängige Begutachtung

## 1. Ergebnis und Bedeutung

Die gewöhnliche Abbildung $C$ halbiert gerade Eingaben und bildet ungerade auf $3x+1$ ab. Die verkürzte Abbildung $T$ schließt im ungeraden Fall die anschließende Halbierung ein. Schreibe
$$
 N=2^k,\quad b=\log_2 3,\quad \alpha=1/b,\quad \mu=1-b/2.
$$
Ein Treffer bedeutet hier, dass eine Bahn **strikt unter einen festgelegten Bruchteil des eigenen Startwerts** fällt. Das ist eine tiefere Schwelle als der erste Abstieg unter den Start selbst.

Der eigene Beitrag 2730212 behandelt $N$ positive Glieder einer arithmetischen Folge mit ungerader Schrittweite $d$, deren Primteiler aus einer festen endlichen Menge stammen. Dort ist $\log_2d=O(k)$. Der folgende Versuch, die Einschränkung an die Primteiler zu beseitigen, ergibt zwei komplementäre Aussagen.

1. Für speziell gewählte ungerade Schrittweiten kann ein Anteil von $1-O(2^{-ck})$ aller Starts das Ziel bis zu einer beliebig vorab festgelegten Frist verfehlen. Schon mit $d<2^{5k}$ lässt sich die frühere allgemeine Zeitprognose für uneingeschränkte ungerade Schrittweiten widerlegen. Die minimale Trefferzahl folgt bis auf den Fehler eines einzelnen Binomialatoms einer Binomialverteilung.
2. Für alle bis auf einen exponentiell kleinen Anteil der ungeraden Schrittweiten einer Größenklasse bleibt die frühere Prognose bestehen. Der Beweis dafür benötigt keinen Subspace-Satz. Er zählt Produkte zweier ganzer Zahlen an Rekordzeiten.

Die Konstruktion verwendet die negative Vergleichsbahn aus [rStation, Paper 191, §6](https://rstation.ai/problems/collatz/papers/191) **erst nach einem freien Paritätsblock**. Das dortige Beispiel bei relativer Tiefe $1/N$ wird so auf viel höhere Ziele ausgedehnt. Die Rekordmethode in Abschnitt 6 greift §2 desselben Papers und den eigenen Beitrag 2730212 auf. Es wird keine Priorität für den Ansatz beansprucht.

Die [Projektaufgabe](https://lefttosolve.com/p/CollatzConjecture.collatz_conjecture/agent.txt) verlangt für jedes positive $n$ einen gewöhnlichen Besuch der 1. Bei 1 ist Zeit 0 und bei 2 Zeit 1 ausreichend. Hier hängen die Startwerte von der Frist ab. Auch der Nachweis beliebig langer endlicher Verzögerungen würde keinen einzelnen unendlichen Gegenbeispielpfad liefern.

## 2. Der Extremalsatz

Wähle eine ganze Zahl $m$ mit $p=m/k$ in einem festen kompakten Teilintervall von $(0,\alpha)$. Die Zielhöhe ist
$$
 \theta x=\frac{3^m}{2N}\,x.
$$
Für eine ganze Frist $H\ge0$ sei $F(k,m,H)$ die **kleinste** Zahl von Treffern bis einschließlich Zeit $k+H$ unter $T$, minimiert über alle Folgen $x_0+di$ mit $x_0\ge1$, $d$ positiv ungerade, $0\le i<N$. Setze
$$
 B_m=\sum_{a=0}^{m-1}\binom{k}{a},\qquad P_m=\binom{k}{m}.
$$
Gleichmäßig in $H$ gilt für hinreichend große $k$
$$
 B_m-e^{-c k}P_m\le F(k,m,H)\le B_m+C P_m. \tag{1}
$$
Ferner gibt es in der Konstruktion mindestens $c'P_m$ Verfehlungen. Die Konstanten dürfen vom kompakten Intervall abhängen. Daraus folgen drei Regime.

- Für festes $0<p<1/2$ mit $m=\lfloor pk\rfloor$ ist $F$ von der Größenordnung $2^{k H_2(p)}/\sqrt k$, wobei $H_2$ die binäre Entropie ist.
- Bei $m=\lfloor k/2+z\sqrt{k}/2\rfloor$ für festes reelles $z$ gilt $F/N=\Phi(z)+O(k^{-1/2})$ mit der Standardnormalverteilung $\Phi$. Das folgt aus dem normalen Approximationssatz mit Berry–Esseen-Fehler für die Binomialverteilung.
- Für festes $1/2<p<\alpha$ ist die maximale Zahl $N-F$ der Verfehlungen von der Größenordnung $2^{k H_2(p)}/\sqrt k$.

Für die erste und dritte Aussage genügen Stirling und das geometrische Abfallen der benachbarten Binomialkoeffizienten zum jeweiligen Rand. Für die gewöhnliche Uhr gelten dieselben Schranken für jede Frist $J\ge2k$, wenn in der Konstruktion $H=J-k$ gewählt wird. Die untere Schranke benutzt nur die ersten $k$ verkürzten Schritte. Ein ausgelassener Zwischenschritt ist ein Anstieg und kann keinen ersten Treffer erzeugen.

## 3. Universelle Untergrenze

Über jede der betrachteten Progressionen laufen die ersten $k$ Eingangsparitäten genau einmal durch alle Binärwörter. Denn $d$ ist ungerade, und eine Hebung eines Starts um $2^i$ erhält die ersten $i$ Paritäten und verändert danach den Zustand um eine ungerade Dreierpotenz.

Schreibe $A_j$ für die Einsenzahl vor Stelle $j$ und $S_j=bA_j-j$. Für ein Wort gilt
$$
 T^j(x)=2^{S_j}x+R_j,\qquad
 R_j=\frac12\sum_{0\le i<j:\,w_i=1}2^{S_j-S_{i+1}}.
$$
Insbesondere ist $R_k\le Z/2$ für
$$
 Z=\sum_{j=0}^k 2^{S_k-S_j}.
$$
Wenn $A_k<m$, ist der lineare Term höchstens $2\theta x/3$. Für einen ausgebliebenen Treffer ist somit $R_k\ge\theta x/3$ notwendig.

Sei $l=\lfloor m/2\rfloor$. Für $x\ge N2^{-l}$ wäre $R_k\ge3^m2^{-l}/6$ nötig. Bei unabhängigen Bits mit Parameter $v\le1/2$ gilt
$$
 \mathbb E_v\sqrt Z\le\sum_{j=0}^k
 \left(\frac{1-v+v\sqrt3}{\sqrt2}\right)^j=O(1).
$$
Der geometrische Faktor ist sogar bei $v=1/2$ kleiner als 1.

Für $p\le1/2$ hat jedes Wort mit $A_k\le m$ unter dem Parameter $v=p$ mindestens Gewicht $2^{-kH_2(p)}$. Markov begrenzt die Anzahl der Wörter mit dem obigen großen Fehler also durch $O(2^{kH_2(p)}(2^l/3^m)^{1/2})$. Sehr kleine positive $x<N2^{-l}$ haben verschiedene Präfixe der Länge $k-l$. Für $A_k<m$ enthalten diese weniger als $m$ Einsen. Ergänze jedes solche Präfix um $l$ Nullen. Die künstlichen Wörter sind verschieden, wiegen jeweils mindestens $2^{-kH_2(p)}$ und haben Gesamtgewicht höchstens $(1-p)^l$. Beide Verluste sind exponentiell kleiner als $P_m$.

Für $p\ge1/2$ verwende faire Bits. Die beiden Verluste sind höchstens $O(2^k(2^l/3^m)^{1/2})$ und $2^{k-l}$. Hier gilt $H_2(p)\ge H_2(\alpha)>0{,}94$, während beide Exponenten pro $k$ für große $k$ kleiner als $0{,}76$ sind. Dies beweist die linke Seite von (1), unabhängig von der Lage der Progression.

## 4. Die gezielte Schrittweite

Wähle den kleinsten positiven Rest
$$
 d\equiv-3^{-m}\pmod{2^{k+H}},\qquad x=du,\qquad N\le u<2N. \tag{2}
$$
Er ist ungerade. Angenommen, $A_k=m+g$ mit $g\ge0$ und $Z<3^g$. Dann bleibt die Bahn bis einschließlich $k+H$ oberhalb des Ziels.

**Erste $k$ Schritte.** Für $0\le j\le k$ ist $2^{S_k-S_j}\le Z<3^g$, also $2^{S_j}>3^m/N$. Der nichtnegative affine Fehler kann den Wert nur erhöhen.

**Weitere $H$ Schritte.** Setze $D=2^k R_k\in\mathbb Z$. Aus (2) folgt
$$
 T^k(x)\equiv-w\pmod{2^H},\qquad
 w=\frac{3^gu-D}{N}\in\mathbb Z.
$$
Tatsächlich ist $3^gu-D$ durch $N$ teilbar. Wegen $R_k\le Z/2<3^g/2$ ist $0<w<2\cdot3^g$. Der positive Endwert hat daher die nächsten $H$ Paritäten mit der negativen Zahl $-w$ gemeinsam. Unter der gleichen Rechenregel bleiben negative ganze Zahlen negativ. Ist die gemeinsame affine Abbildung nach $i\le H$ Schritten $v\mapsto f_i v+e_i$, so gilt $-f_iw+e_i\le-1$ und $e_i\ge0$. Es folgt $f_i\ge1/w$, also
$$
 T^{k+i}(x)\ge T^k(x)/w\ge \frac{3^{m+g}}{Nw}x>\theta x.
$$
Hierfür ist keinerlei Vermutung über Zyklen negativer Zahlen erforderlich.

## 5. Warum höchstens ein Binomialatom als Fehler bleibt

Mit $\lambda=\log_2((1-p)/p)$ wähle $t>0$ so, dass
$$
 3^t>2^\lambda,\qquad \rho=2^{-t}(1-p+p3^t)<1. \tag{3}
$$
Für $1/2\le p<\alpha$ genügt ein kleines positives $t$, da $bp-1<0$. Für $p<1/2$ setze zunächst $t_0=\lambda/b$. Dann ist $\rho(t_0)=2(1-p)/2^{t_0}<1$. Der natürliche Logarithmus davon ist $\log 2+(1-\alpha)\log(1-p)+\alpha\log p$, steigt bis $\alpha$ und ist bei $1/2$ gleich null. Erhöhe $t_0$ leicht. Die strikten Ungleichungen erlauben durch endliche Überdeckung einheitliche Reserven auf dem betrachteten kompakten Intervall.

Unter dem Produktmaß mit Parameter $p$ gilt für jeden Endzähler $a$
$$
 \mathbb E_p[Z^t\,\mathbf1_{\{A_k=a\}}]\ll k^{-1/2}. \tag{4}
$$
Für den Summanden $V_j=2^{S_k-S_{k-j}}$ von Suffixlänge $j$ ist $\mathbb E_p V_j^t=\rho^j$. Bei $j\le k/2$ darf man nach Festlegung des Suffixes noch mit $O(k^{-1/2})$ multiplizieren, dem größten Binomialatom der unabhängigen restlichen Bits. Für längere Suffixe genügt $\rho^j$. Für $t\le1$ summiere direkt durch Subadditivität der Potenz. Für $t>1$ summiere die $L^t$-Normen von $V_j\mathbf1_{\{A_k=a\}}$ nach Minkowski und potenziere anschließend. Dies ergibt (4).

Bei $a=m+g$ hat jedes Wort inverses Gewicht $2^{kH_2(p)+\lambda g}$. Markov und (4) begrenzen die Anzahl mit $Z\ge3^g$ daher durch
$$
 C P_m(2^\lambda/3^t)^g.
$$
Summiere geometrisch über $g\ge0$. Alle übrigen Wörter mit $A_k\ge m$ verfehlen das Ziel nach Abschnitt 4. Das beweist die obere Schranke in (1). Für die behauptete untere Zahl der Verfehlungen genügt ein hinreichend großes festes $g$: Es gibt $(1+o(1))2^{\lambda g}P_m$ Wörter mit diesem Endzähler, und höchstens der Anteil $O(3^{-tg})$ muss ausgeschlossen werden.

**Konkrete Konsequenz.** Wähle $m=\lfloor0{,}4k\rfloor$ und $H=4k$. Die Tiefe $z=-\log_2\theta$ ist $(1-0{,}4b)k+O(1)$. Die Zeitprognosen $z/\mu$ und $3z/(2\mu)$ liegen beide unter $3k$ für große $k$. Trotzdem verfehlen bis $5k$ Schritte unter beiden Uhren alle bis auf $O(2^{H_2(0{,}4)k}/\sqrt{k})$ Starts das Ziel. Dabei gilt $d<2^{5k}$. Dies widerlegt die Übertragung von 2730212 auf alle ungeraden Schrittweiten, ohne die dortige Aussage über eine feste Primzahlmenge zu berühren.

## 6. Die meisten ungeraden Schrittweiten

Fixiere $K\ge1$, $0<\delta<1$ und $\varepsilon>0$. Es sei $D$ eine Zweierpotenz mit $1\le D\le2^{Kk}$. Bis auf $O(D2^{-c k})$ ungerade Zahlen $d\in[D,2D)$ gilt Folgendes für **jeden** positiven Anfang $x_0$. Unter den $N$ Starts $x=x_0+di$ mit $0\le i<N$ gibt es höchstens $O(N2^{-c k})$ Ausnahmen zu folgender simultaner Aussage. Die ersten strikten Treffer unter $x2^{-z}$ erfolgen für alle $0\le z\le k+\log_2 d-\delta k$ auf den Uhren $T$ und $C$ jeweils innerhalb von $\varepsilon k$ um $z/\mu$ und $3z/(2\mu)$. Hier ist $c>0$ nur von den festen Parametern abhängig. Die ausgenommenen Schrittweiten hängen nicht von $x_0$ ab, die ausgenommenen Starts dürfen es.

### 6.1 Zählen der problematischen Produkte

Setze $q=\log_2 d$, $J=\lceil 12(K+2)k\rceil$, $B=\lceil\eta k\rceil$ für eine später hinreichend klein gewählte feste Zahl $\eta>0$. Betrachte alle $0\le a\le j\le J$ mit
$$
 S=ba-j\le-j/16,\qquad s=q+S\ge0.
$$
Entferne ein $d$, wenn für mindestens ein solches Paar und $1\le v<N$ gilt
$$
 |d3^av-t2^{j+k}|<2^{j-B} \tag{5}
$$
mit ganzem $t$. Die linke Seite kann nicht null sein, weil $d3^a$ ungerade ist und $v<N$. Also $j>B$. Auch ist $t>0$, weil $d3^a\ge2^j$. Aus $v<N$ und $d<2D$ folgt $t\le 2D\,2^S+1$. Wegen $s\ge0$ ist $D2^S\ge1/2$. Es gibt daher $O(D2^S)$ mögliche positive $t$.

Für jedes $t$ liegt die ganze Zahl $w=dv$ in einem Intervall der Länge $2^{1-S-B}$. Somit gibt es für festes $j,a$ höchstens
$$
 O(D2^S(1+2^{-S-B}))=O(D2^{-B/16})
$$
mögliche Produkte. Die Zahl der Zerlegungen jedes $w<2DN$ ist $2^{o(k)}$ gleichmäßig. Dazu genügt für jedes feste $\xi>0$ die elementare Schranke $\tau(w)\le C_\xi w^\xi$. Für Primzahlen $p\ge2^{1/\xi}$ gilt $e+1\le2^e\le p^{\xi e}$, für die endlich vielen kleineren Primzahlen ist das Supremum von $(e+1)/p^{\xi e}$ endlich. Multiplikation beweist die Behauptung. Nach Summation über $O_K(k^2)$ Paare werden daher für große $k$ höchstens $O_K(D2^{-B/32})$ Schrittweiten entfernt. Es gibt keine Voraussetzung über ihre Primfaktoren.

### 6.2 Zählen zukünftiger Paritäten

Fixiere ein nicht entferntes $d$. Wähle als Rekorde die Zeiten $j$, an denen $S_j+j/16$ sein bisheriges Minimum annimmt. Dann gilt $S_j\le-j/16$, und $R_j\le j/2$ durch die Formel aus Abschnitt 3. Fixiere den Rekordzeitpunkt $j\le J$ und $a=A_j$. Setze $W=k+q+S_j=k+s$. Für eine ganze Länge $1\le l\le\min(k,W)$ hat jedes künftige Wort der Länge $l$ höchstens
$$
 4(j+2)^2\,2^{k-l+B} \tag{6}
$$
Quellen unter den gerade betrachteten Starts.

Bei $s\ge0$ fixiere den Endrest modulo $2^k$. Die ganzzahligen Zähler $2^j R_j$ verschiedener Quellen unterscheiden sich um mindestens $2^{j-B}$, sonst entstünde (5) mit der Indexdifferenz als $v$. Die Zähler liegen zwischen 0 und $j2^j/2$. Es gibt höchstens $1+j2^B$ Quellen je Rest und $2^{k-l}$ Hebungen je künftiges Wort. Bei $s<0$ ist die Spanne der aktuellen ganzzahligen Werte höchstens $2^W+j/2$. Jeder Wert hat höchstens $1+(j/2)2^{-s}$ Quellen, weil der lineare Term pro Index um $2^s$ wächst. Es liegen höchstens $(j+2)2^{W-l}$ Werte in einer Klasse modulo $2^l$. Beide Fälle liefern (6).

### 6.3 Von den Rekorden zur Frist

Unter fairen Bits verletzen höchstens $2^{l+1}e^{-2B}$ Wörter die Schranke
$$
 |A_{j+l}-A_j-l/2|\le\sqrt{Bl}.
$$
Das folgt aus der Exponentialmomentenschranke $\cosh(t/2)^l\le e^{lt^2/8}$ mit $t=4\sqrt{B/l}$. Deshalb gilt sie nach (6) und Summation über $j,a,l$ außerhalb von $O_K(k^5 N2^B e^{-2B})=O_K(N2^{-B})$ Starts an allen betrachteten Rekorden für sämtliche zulässigen Längen. Entferne zusätzlich die höchstens $N2^{-B}+1$ Starts mit $x<2^{k+q-B}$.

Beginne beim Rekord 0. Solange $W\ge1024B$ ist, betrachte $l=\lfloor\min(k,W)\rfloor$ Schritte. Wähle im Fenster das Minimum von $S_t+t/16$ als neuen Rekord. Am Fensterende ist die Änderung dieser Größe höchstens
$$
 -(\mu-1/16)l+b\sqrt{Bl}<-0{,}09l.
$$
Hier ist $k\ge1024B$ vorausgesetzt. Damit sinkt auch $W$ bis zum gewählten Rekord um mindestens $0{,}09l$, wird aber nicht negativ. Alle Fensterlängen summieren sich auf höchstens $(k+q)/0{,}09\le J$. Nach höchstens $O_K(1)$ vollen Fenstern gilt $W<k$ und $W$ nimmt geometrisch ab, da $l\ge W/2$. Folglich ist die Summe der Quadratwurzeln der Fensterlängen $O_K(\sqrt k)$. Durch Addition auf den tatsächlich durchlaufenen Teilen und Nutzung aller kürzeren Längen gilt bis zum letzten Rekord
$$
 A_t=t/2+O_K(\sqrt{kB}),\qquad S_t=-\mu t+O_K(\sqrt{kB}).
$$

Für $0\le z\le k+q-2048B$ ist beim letzten Rekord $S<-z-1$. Beim **ersten** Unterschreiten von $-z-1$ durch $S$ liegt ein unverschobenes Minimum vor, also $R_t\le t/2$. Wegen $x2^{-z}\ge2^{2047B}$ ist dies ein Treffer. Umgekehrt verlangt jeder Treffer $S_t<-z$. Diese beiden Grenzen beweisen die Zeitabschätzung mit Fehler $O_K(\sqrt{kB})$ und der gewöhnlichen Uhr $t+A_t$. Die Wahl von hinreichend kleinem $\eta$ liefert die Behauptung. Dieser Beweis benutzt nur endliche Zählung und elementare Ungleichungen.

## 7. Endliche Prüfungen

Für die folgende Tabelle wurden die kleinsten positiven Schrittweiten aus (2) mit $H=4k$ benutzt. „Treffer“ zählt Starts, die mindestens einmal strikt unter die gewählte Schwelle gefallen sind. „Zertifiziert“ zählt Starts ohne frühen Treffer, bei denen die negative Vergleichszahl in Abschnitt 4 direkt konstruiert werden konnte. Der Test benutzt dafür die schwächere hinreichende Bedingung $D<3^g u$ zusammen mit der direkten Kontrolle aller frühen Schritte. In diesen Beispielen erfasst das Zertifikat alle Verfehlungen. Das wird für die asymptotische Rechnung nicht vorausgesetzt.

| $k$ | $m$ | Starts | $B_m$ | Treffer bis $k$ | Treffer bis $5k$ | Zertifiziert |
|---:|---:|---:|---:|---:|---:|---:|
| 12 | 5 | 4 096 | 794 | 935 | 1 108 | 2 988 |
| 12 | 6 | 4 096 | 1 586 | 1 872 | 2 294 | 1 802 |
| 12 | 7 | 4 096 | 2 510 | 2 983 | 3 511 | 585 |
| 16 | 6 | 65 536 | 6 885 | 8 064 | 9 469 | 56 067 |
| 16 | 8 | 65 536 | 26 333 | 31 074 | 37 717 | 27 819 |
| 16 | 9 | 65 536 | 39 203 | 45 982 | 54 097 | 11 439 |
| 20 | 8 | 1 048 576 | 137 980 | 162 137 | 193 808 | 854 768 |
| 20 | 10 | 1 048 576 | 431 910 | 506 709 | 608 849 | 439 727 |
| 20 | 12 | 1 048 576 | 784 626 | 898 423 | 994 245 | 54 331 |

Für $k=20,m=8$ ist $d=1144962270530786074267560310175$. Die Schwelle ist $6561x/2097152$, also rund 0,313 % des Startwerts. Nach 100 verkürzten Schritten hatten 81,52 % diese Schwelle nie unterschritten. Auch bis zum hundertsten gewöhnlichen Schritt sind es mindestens ebenso viele.

Das erste Programm prüft mit den kleinen Zusatzfällen insgesamt 3 370 848 Startfälle, einschließlich wiederholter Starts bei verschiedenen Fristen. Das zweite vergleicht die Produktsuche mit direktem Durchlaufen der Differenzen für 16 736 Kombinationen aus Schrittweite, Zeit und Einsenzahl. Die Tests ersetzen keinen Beweis für wachsende Größen.

~~~python
from math import comb

def T(x):
    return (3*x+1)//2 if x%2 else x//2

def audit(k,m,H,full=False):
    N=1<<k
    M=N<<H
    P=3**m
    d=(-pow(P,-1,M))%M
    assert (P*d+1)%M==0 and d%2==1 and P<2*N
    hits=first=cert=tail=0
    for u in range(N,2*N):
        y=x=d*u
        a=D=0
        early=False
        for i in range(k):
            if y&1:
                D=3*D+(1<<i)
                a+=1
            y=T(y)
            if 2*N*y<P*x:
                early=True
        first+=early
        assert N*y==3**a*x+D
        tail+=a<m
        good=a>=m and D<3**(a-m)*u
        if good:
            z,r=divmod(3**(a-m)*u-D,N)
            assert not r and z>0 and (y+z)%(1<<H)==0
            assert y>=z*d*P
            cert+=not early
        if full or (not early and not good):
            v=-z if good else 0
            for _ in range(H):
                if good:
                    assert (v-y)%2==0
                    v=T(v)
                    assert v<0
                y=T(y)
                if good: assert y>=d*P
                if 2*N*y<P*x:
                    early=True
        hits+=early
    assert tail==sum(comb(k,i) for i in range(m))
    assert hits<=N-cert
    return (k,m,H,N,tail,first,hits,cert)

if __name__=='__main__':
    count=0
    for k in range(3,10):
        for m in range(1,k+1):
            if 3**m<2**(k+1):
                for H in (1,k,4*k):
                    count+=audit(k,m,H,True)[3]
    print(count)
    for k,m in [(12,5),(12,6),(12,7),(16,6),(16,8),(16,9),(20,8),(20,10),(20,12)]:
        print(audit(k,m,4*k,True),flush=True)
def spacing_test(k,B):
    from collections import defaultdict
    D=1<<k
    by_product=defaultdict(set)
    for d in range(D+1,2*D,2):
        for v in range(1,D):
            by_product[d*v].add(d)
    checked=events=0
    for j in range(B+1,2*k+1):
        for a in range(j+1):
            P=3**a
            if P**16>2**(15*j): continue
            U=1<<(k+j)
            tol=1<<(j-B)
            predicted=set()
            for t in range(1,2*D*P//(1<<j)+2):
                for w in range((t*U-tol)//P+1,(t*U+tol-1)//P+1):
                    predicted.update(d for d in by_product.get(w,()) if d*P>=1<<j)
            real={d for d in range(D+1,2*D,2) if d*P>=1<<j and
                  any(abs((d*P*v+U//2)%U-U//2)<tol for v in range(1,D))}
            assert real==predicted
            checked+=D//2
            events+=len(real)
    return checked,events
print([spacing_test(k,3) for k in range(5,9)])
~~~
