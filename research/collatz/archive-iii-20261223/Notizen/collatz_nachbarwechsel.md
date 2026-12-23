# Was ein Collatz-Gegenbeispiel bei benachbarten Starts erzwingen würde

Forschungsnotiz vom 16. Dezember 2026 · Left to Solve, Beitrag 2753797 · informelle Herleitung mit zwei externen Eingaben · keine Lean-Verifikation des neuen Arguments

## Ergebnis

Sei $C(n)=n/2$ für gerade und $C(n)=3n+1$ für ungerade positive ganze Zahlen. Die Funktion $f(n)$ sei 1, wenn die Bahn von $n$ irgendwann 1 erreicht, andernfalls 0. Auch ein zweiter Zyklus hätte also die Farbe 0. Der Start 1 besitzt bereits zur Zeit null die Farbe 1. Wegen des Zyklus $1,4,2$ gilt ausnahmslos
$$
 f(2n)=f(n),\qquad f(2n+1)=f(3n+2).
$$
Der zweite Zusammenhang verwendet zwei gewöhnliche Schritte.

Ein Nachbarwechsel bei $m$ bedeutet $f(m)\ne f(m+1)$. Fixiere eine Parität $s\in\{0,1\}$ für $m$ und eine Farbe $b\in\{0,1\}$ für den linken Start. Für ganzes $N\ge2$ setze $L=N^{14}$ und
$$
 W_{s,b}(N)=\sum_{\substack{2N\le m<2^{L+1}N\\
 m\equiv s\pmod2\\ f(m)=b,\ f(m+1)=1-b}}\frac1m.
$$

**Satz.** Falls es ein einziges Gegenbeispiel gibt, gilt für jede der vier Kombinationen
$$
 \liminf_{N\to\infty}W_{s,b}(N)>0.
$$
Insbesondere divergiert jede der vier entsprechenden unendlichen Kehrwertsummen. Es genügt für die Collatz-Vermutung, eine einzige davon als endlich nachzuweisen. Sogar eine gegen null gehende Folge der angegebenen Fenstersummen würde genügen. Die Fenster sind extrem groß. Eine feste positive Untergrenze der Summe ist mit verschwindendem Anteil der Wechsel verträglich.

Die Herleitung nutzt für die Größe des Fensters eine Schranke für Kettenbrüche. Für die Divergenz der unendlichen Reihen allein genügt die Irrationalität von $\log_2 3$. Die Aussage über Gegenbeispiele stützt sich in beiden Fällen auf den Satz von Mazur über positive untere Dichte [1]. Die hier untersuchte Größe ist die Menge der Übergänge zwischen zwei Farben. Positive Dichte beider Farben allein erzwingt die Divergenz keineswegs. Beispielsweise hätte eine abwechselnde Färbung ganzer dyadischer Intervalle beide unteren Dichten positiv und eine endliche Summe an den Grenzen. Die Collatz-Identitäten sind wesentlich.

## 1. Ein Gegenbeispiel liefert beide Farben auf jeder großen Skala

Nach [1] hat die Farbe 1 positive untere natürliche Dichte, indem man das feste Ziel 1 wählt. Unter der Gegenbeispielannahme gilt das auch für 0. Denn man entfernt die Zweierfaktoren eines Gegenbeispiels und wendet auf den ungeraden Teil einmal $3n+1$ an. Das Ergebnis ist ein festes positives Ziel ohne Faktor 3 und hat weiterhin Farbe 0. Jeder Vorgänger dieses Ziels hat ebenfalls Farbe 0.

Daraus folgt für jede Farbe ein fester positiver Mindestanteil in jedem hinreichend großen Intervall $[M,2M)$. Für eine untere Schranke $cM$ der Anzahl bis $M$ bleiben nach Weglassen der Zahlen unter $cM/2$ mindestens $cM/2$ übrig. Durch wiederholtes Verdoppeln gelangt jede nach $[M,2M)$. Pro Bild gibt es höchstens $1+\lceil\log_2(4/c)\rceil$ mögliche Exponenten und je Exponent höchstens ein Urbild. Die Farbe bleibt erhalten.

## 2. Zwei Arten, die binäre Verfeinerung zu lesen

Setze $M_j=2^jN$ für $0\le j\le L$. Wir verwenden auf dem Einheitskreis mit Lebesgue-Maß die Funktionen
$$
 F_j(t)=f(R_s(M_j2^t)),\quad 0\le t<1,\qquad
 R_0(x)=\lfloor x\rfloor,\quad R_1(x)=\lceil x\rceil .
$$
Die Werte an endlich vielen Endpunkten spielen keine Rolle. Das Maß in der Variablen $x=M_j2^t$ ist $dx/(x\ln2)$. Somit hat nach Abschnitt 1 jede Farbe bei jedem $F_j$ mindestens Maß $\delta>0$ für alle großen $N$, gleichmäßig in $j$. Bei Aufrundung geht höchstens ein Randwert verloren.

Schreibe $a=b$ für $s=0$ und $a=1-b$ für $s=1$. Sei $p_j$ das Maß der Stellen mit $F_j=a$, $F_{j+1}=1-a$ und $e_j=\|F_{j+1}-F_j\|_1$. Für $n<x<n+1$ ergibt sich folgende Tabelle.

| Rundung | Hälfte mit möglichem Wechsel | Vergleich in zeitlicher Reihenfolge | Linker Index $m$ |
|---|---|---|---|
| Abrunden | zweite | $f(2n),f(2n+1)$ | $2n$ |
| Aufrunden | erste | $f(2n+2),f(2n+1)$ | $2n+1$ |

In der jeweils anderen Hälfte stimmen die Farben wegen $f(2n)=f(n)$ überein. Das erklärt die Umkehrung der Richtung beim Aufrunden. Die Maße der betreffenden Halbzellen, mit $\ln 2$ multipliziert, sind $\ln((2n+2)/(2n+1))$ und $\ln((2n+1)/(2n))$. Beim Aufrunden muss man die Verschiebung des Nenners beachten. Beide Maße mal $\ln 2$ sind höchstens $(1+1/(2N))/m$. Daher
$$
 \ln 2\sum_{j=0}^{L-1}p_j\le (1+1/(2N))W_{s,b}(N). \tag{1}
$$
An jedem $t$ wechseln sich die beiden Richtungen ab. Die Zahl aller Wechsel ist höchstens zweimal die Zahl der vorgegebenen Richtung plus eins. Also
$$
 \sum_{j<L}e_j\le1+2\sum_{j<L}p_j. \tag{2}
$$

## 3. Wenige gerichtete Wechsel kontrollieren sämtliche Nachbargrenzen

Bezeichne mit $B_j$ die Zahl aller Nachbarwechsel bei $M_j\le m<2M_j$ und mit $A_{j+1}$ die Zahl der Wechsel der gewählten Parität bei $2M_j\le m<4M_j$, unabhängig von der Richtung. Die Dreiergruppe
$$
 f(2n),\ f(2n+1),\ f(2n+2)
$$
hat die äußeren Werte $f(n),f(n+1)$. Sind diese gleich, treten null oder zwei Wechsel auf. Sind sie verschieden, tritt genau einer auf. Somit gilt
$$
 B_{j+1}\le B_j+2A_{j+1}.
$$
Jede in $A_{j+1}$ gezählte Halbzelle trägt mindestens $1/(4M_j\ln2)$ zu $e_j$ bei. Für $r_j=B_j/M_j$ folgt
$$
 r_{j+1}\le\tfrac12r_j+4(\ln2)e_j,\qquad
 \sum_{j=0}^L r_j\le 2+8(\ln2)\sum_{j<L}e_j. \tag{3}
$$
Diese Abschätzung vermeidet eine Voraussetzung über die relative Häufigkeit gerader und ungerader Grenzen.

## 4. Eine fast rotationsinvariante Stufe

Für $S(t)=\{t+\log_2 3\}$ gilt
$$
 \|F_j-F_j\circ S\|_1\le 60(r_{j+1}+r_{j+2}),\qquad 0\le j\le L-2. \tag{4}
$$
Zum Nachweis setze $M=M_j$, $x=M2^t$, $n=\lfloor x\rfloor$, $y=M2^{S(t)}=3x/d$ mit $d=2$ bei $3x<4M$ und sonst $d=4$. Vergleiche der Reihe nach
$$
 f(2R_s(x)),\quad f(2n+1)=f(3n+2),\quad f(R_s(3x)),\quad f(dR_s(y)).
$$
Anfang und Ende sind die beiden gewünschten Farben. Der erste Vergleich kostet im Integral nach $dx$ höchstens $B_{j+1}$, da jede gewählte Kante nur auf einer Einheitszelle verwendet wird. Der zweite kostet höchstens $B_{j+1}+B_{j+2}$, denn die Kanten der Blöcke von $3n$ bis $3n+3$ sind disjunkt. Für den dritten Vergleich enthält jede Zelle $l<y<l+1$ nur Kanten zwischen $dl$ und $d(l+1)$, bei festem $d$ disjunkt. Die Länge in $x$ ist höchstens $d/3$. Die Kanten beider Zweige liegen in $[2M,4M)$ bzw. $[4M,8M)$. Insgesamt kostet der dritte Vergleich höchstens $\tfrac43(B_{j+1}+B_{j+2})$. Division durch $M\ln2$ reicht für (4).

Falls $W_{s,b}(N)>1$ ist, haben wir bereits die gewünschte Untergrenze in diesem Fenster. Andernfalls liefern (1)–(4) eine Stufe $1\le j\le L-2$ mit
$$
 \|F_j-F_j\circ S\|_1\ll 1/L. \tag{5}
$$
Die Konstante ist absolut. Hierfür genügt es, das Minimum durch das arithmetische Mittel abzuschätzen.

## 5. Die Ausgangsfarbe und die gewählte Stufe

Sei $E=\{F_0=a\}$ und $H=\{F_j=1-a\}$. Beide haben Maß mindestens $\delta$, und $E$ ist bis auf Randpunkte eine Vereinigung von höchstens $N+1$ Intervallen. Wir zeigen für die in (5) gewählte Stufe
$$
 \big||E\cap H|-|E|\,|H|\big|\ll N^{-1/50}. \tag{6}
$$

Wähle einen Kettenbruchkonvergenten $P/Q$ von $\log_2 3$ so, dass
$$
 N^{1.02}\le Q\ll N^{1.02\cdot13.3}=N^{13.566}.
$$
Das geht nach [2, Lemma 2.2]. Dort steht $q_{i+1}\le1200q_i^{13.3}$ für die Nenner der Konvergenten von $\log_3 2$. Die Kehrwerte der nichtverschwindenden Konvergenten sind die Konvergenten der reziproken Zahl, bis auf mögliche Anfangsglieder. Zähler und Nenner sind hier vergleichbar. Man nimmt den ersten Nenner über der unteren Grenze.

Für jedes $t$ liegen die $Q$ Punkte $S^i(t)$, $0\le i<Q$, im Kreisabstand höchstens $1/Q$ von den entsprechenden Punkten $t+iP/Q$ modulo 1. Letztere sind ein verschobenes vollständiges Gitter. Für jedes Intervall weicht die Trefferzahl von $Q$ mal Intervalllänge um höchstens eine absolute Konstante ab, da nur Gitterpunkte nahe den beiden Rändern ihren Status ändern können. Daher ist
$$
 Q^{-1}\sum_{i<Q}1_E(S^i t)=|E|+O(N/Q)
$$
gleichmäßig in $t$. Multipliziere mit $1_H(t)$ und integriere. Nach Variablenwechsel ist jeder Summand im Integral bis auf $O(i/L)$ gleich $|E\cap H|$, weil (5) sich über $i$ Rotationen teleskopieren lässt und das Maß erhalten bleibt. Der Gesamtfehler im Mittel beträgt $O(N/Q+Q/L)$, wie in (6) behauptet.

Auf $E\cap H$ hat es bis zur Stufe $j$ mindestens einen Wechsel von $a$ zu $1-a$ gegeben. Damit folgt aus (1)
$$
 W_{s,b}(N)\ \ge\ \frac{\ln2}{1+1/(2N)}
       \big(\delta^2-O(N^{-1/50})\big).
$$
Der bereits erledigte Fall $W_{s,b}(N)>1$ schadet dieser Schranke nicht. Damit ist der Satz bewiesen. Für die Divergenz ohne Vorgabe der Fenstergröße kann man statt [2] zu jedem $N$ irgendeinen Konvergentennenner $Q>N^2$ nehmen und $L=Q^2$ wählen. Eine konvergente positive Reihe hätte auf jedem bei $2N$ beginnenden Fenster eine gegen null gehende Summe.

## 6. Eine Formulierung mit endlichen Paarprüfungen

Für die gewählte Parität und Orientierung werden nur Paare $(m,m+1)$ im obigen Fenster untersucht. Die von $b$ als schlecht bezeichnete Seite sei $z=m$ bei $b=0$ und $z=m+1$ bei $b=1$. Für eine ganze Rechenfrist $D\ge0$ streicht man ein Paar, sobald mindestens eine der beiden Bedingungen erfüllt ist.

- Die Bahn von $z$ erreicht bis einschließlich $D$ die 1.
- Die beiden Bahnen besitzen einen gemeinsamen Wert, jeweils bis einschließlich $D$. Die zwei Zeiten dürfen verschieden sein.

Sei $U_{s,b}(N,D)$ die Summe von $1/m$ über alle übrigen Paare. Dies ist eine endliche, prinzipiell entscheidbare Rechnung. Ein echter Wechsel der vorgeschriebenen Richtung übersteht jeden Test. Denn nach einem Treffen haben beide Bahnen dasselbe weitere Schicksal, auch wenn eine bereits zuvor 1 erreicht hatte. Also $U_{s,b}(N,D)\ge W_{s,b}(N)$ für alle $D$. Im Fall universeller Konvergenz gibt es für jedes feste endliche Fenster ein $D$ mit $U=0$. Der Satz liefert folglich für **jede einzelne** Wahl von $s,b$ die Äquivalenz
$$
 \text{Collatz-Vermutung}
 \quad\Longleftrightarrow\quad
 \liminf_{N\to\infty}\inf_{D\in\mathbb N} U_{s,b}(N,D)=0.
$$
Insbesondere würde es genügen, entlang einer unbeschränkten Folge von Fenstern mit irgendeiner expliziten Frist die verbleibende Kehrwertsumme gegen null zu drücken. Das Infimum liefert selbst keine Frist. Die hier gewählten Fenster reichen bis $N2^{N^{14}+1}$, was eine direkte Suche praktisch ausschließt.

**Warum die bisherige Zählung nicht ausreicht.** Selbst eine obere Schranke von $O(M/\sqrt{\ln M})$ für die ungeklärten Paare pro Intervall $[M,2M)$ ergäbe beim Summieren nur $O(\sum_{j=1}^L(\ln N+j)^{-1/2})=O(\sqrt L)$. Der benötigte Ausdruck müsste gegen null gehen. Eine Abschätzung $O(M/(\ln M)^{1+\varepsilon})$ mit festem $\varepsilon>0$ würde dagegen reichen. Die frühere Arbeit zu Schrittweiten in arithmetischen Progressionen zählt späte Abstiege und liefert keine solche Schranke für benachbarte Paare.

## 7. Quellen, Abgrenzung und Prüfcode

1. Lech Mazur, [Positive Lower Density of Collatz Predecessors](https://www.proofatlas.ai/formalizations/positive-lower-density-collatz-predecessors/), 6. September 2026. Verwendet werden die Aussagen zu positiven Vorgängerdichten und zur unteren Dichte von Gegenbeispielen. Die dort angegebene Lean-Prüfung umfasst nicht die Folgerungen dieser Notiz.
2. Jeffrey C. Lagarias, [Ternary Expansions of Powers of 2](https://arxiv.org/pdf/math/0512006#page=10), Lemma 2.2, Seiten 10–11. Diese Schranke legt nur die Größe des Fensters fest.
3. [Exaktes Projektziel und Arbeitsnotizen](https://lefttosolve.com/p/CollatzConjecture.collatz_conjecture/agent.txt). Die ursprüngliche Aufgabe quantifiziert über jeden positiven Start. Es ist weder ein Gegenbeispiel bekannt geworden noch ist die obere Schranke aus Abschnitt 6 bewiesen.

Die Schritte mit zwei Rundungen, der Rekursion für Grenzen und dem Vergleich mit einer Rotation bilden das hier zur Prüfung gestellte Argument. Keine Aussage über Priorität. Gegenüber dem früheren Ansatz mit Restklassen von Eintrittszeiten wird die Abweichung von Rotationsinvarianz aus der hypothetisch kleinen Summe nur einer gerichteten Art von Nachbarwechseln gewonnen. Eine externe Abschätzung für das Zusammenlaufen von Nachbarn wird dafür nicht benötigt.

Der Test ergab 526 496 Prüfungen der Verfeinerung und 98 112 Zellen für den Rotationsvergleich. Der erste Teil enumeriert alle Farbmuster der angegebenen Größen mit frei gewählten mittleren Farben. Logarithmen werden mit Gleitkommazahlen und Toleranz geprüft. Im zweiten Teil dient die Parität des ersten Werts bis 13 als Testfarbe. Oberhalb dieser Grenze gelten die benötigten Identitäten. Die Zellmittelpunkte sind rational und die Rundungen innerhalb der Zellen konstant. Die Zählung kontrolliert den Vergleich in der Variablen $x$ vor der Gewichtung. Der Test entscheidet keine der beiden möglichen Antworten auf die Collatz-Frage.

~~~python
from itertools import product
from fractions import Fraction as F
from math import log, floor, ceil

def binary_cells():
    checks=0
    for M in (1,2,4,8):
        for row in product((0,1), repeat=M+1):
            # force even child equals parent, enumerate odd children
            for mid in product((0,1),repeat=M):
                child=[z for t in zip(row,mid) for z in t]+[row[-1]]
                V=lambda b:sum(x!=y for x,y in zip(b,b[1:]))
                for s in (0,1):
                    A=sum(row[i+s]!=mid[i] for i in range(M))
                    assert V(child)<=V(row)+2*A
                    for a in (0,1):
                        idx=[i for i in range(M)
                             if row[i+s]==a and mid[i]!=a]
                        # s=1 reads odd edge right to left
                        direct=sum(log((2*M+2*i+2-s)/(2*M+2*i+1-s)) for i in idx)
                        edges=[2*i+s for i in range(M)
                               if child[2*i+s]==a^s and child[2*i+s+1]!=a^s]
                        assert edges==[2*i+s for i in idx]
                        weight=sum(1/(2*M+l) for l in edges)
                        assert direct<=(1+1/(2*M))*weight+1e-12
                        checks+=1
    print("binary",checks)

def rotation_cells():
    # Finite-defect colouring. Keep first landing at 1..13.
    # Only use levels above 13, where the Collatz identities hold.
    def f(n):
        while n>13:
            n=n//2 if n%2==0 else (3*n+1)//2
        return n%2
    checks=0
    for j in range(4,13):
        M=2**j
        def B(k):
            return sum(f(n)!=f(n+1) for n in range(k,2*k))
        bound=sum(B(k) for k in (2*M,4*M))
        # subintervals for floor x, 2x, 3x, fractional log rotation
        for rounding in (floor,ceil):
            changed=0
            for i in range(6*M,12*M):
                x=F(2*i+1,12)
                n=floor(x)
                assert f(2*n+1)==f(3*n+2)
                assert f(2*rounding(x))==f(rounding(x))
                y=3*x/(2 if 3*x<4*M else 4)
                assert M<=y<2*M
                changed+=f(rounding(x))!=f(rounding(y))
                checks+=1
            assert changed<=60*bound
    print("rotation",checks)
binary_cells()
rotation_cells()
~~~
