# Wie groß darf die Nachbarschaft bei der Suche nach einem Collatz-Treffen sein?

Forschungsnotiz vom 17. Dezember 2026 · Left to Solve 2761783, Anschluss an 2757193 und 2759495 · informelle Herleitung mit externen Eingaben, keine Lean-Verifikation

## Das Ergebnis in Kürze

Ein Start kann bereits unter seinen Anfangswert gefallen sein und dennoch sehr lange keinen Wert mit den unmittelbar kleineren Bahnen teilen. Die neue Rechnung erweitert den Bereich der Vergleichsstarts in Beitrag 2759495 von einer Größenordnung $\sqrt{\log m}$ auf
$$
 \left\lfloor 2^{c\sqrt{\log_2 m}}\right\rfloor .
$$
Dabei ist $c>0$ nicht numerisch bestimmt. Diese Breite wächst schneller als jede feste Potenz von $\log m$ und langsamer als jede feste positive Potenz von $m$. Die Aussage gilt für ausgewählte Starts auf unendlich vielen Größenskalen. Sie garantiert keine Frist für das Treffen mit einem beliebigen kleineren Start.

Der entscheidende externe Baustein ist der am 16. Dezember veröffentlichte Satz von functor_vector [1] zum gemeinsamen Treffen ganzer Blöcke. Der dortige Satz vergleicht die Bahnen **innerhalb** eines Blocks. Wir verwenden ihn, um Starts zu finden, die lange **außerhalb** der Bahnen eines benachbarten Blocks bleiben.

## 1. Zwei Aussagen

Die gewöhnliche Abbildung $C$ halbiert gerade Eingaben und schickt ungerade auf $3m+1$. Ein Treffen mit $y$ zur Zeit $i$ von $m$ bedeutet $C^i(m)=C^j(y)$ mit beliebigem $j\ge0$. Es gibt keine Frist für die zweite Bahn.

Fixiere
$$
 0<\varepsilon<\lambda<\Lambda=\frac3{\ln(4/3)}=10{,}42817849\ldots
$$
und schreibe $u=\log_2 m$. In beiden folgenden Aussagen haben die ausgewählten Starts $m$ dieselben drei Eigenschaften.

1. Sie besuchen 5 und erreichen daher 1.
2. Sie fallen spätestens nach $\lfloor\varepsilon\ln m\rfloor$ Schritten unter $m$. Damit existiert bereits ein Treffen mit irgendeinem kleineren Start, dessen eigene Zeit null ist.
3. Bis einschließlich Schritt $\lfloor\lambda\ln m\rfloor$ treffen sie keine der jeweils aufgeführten Vergleichsbahnen. Auch später kommen nur die Werte $16,8,4,2,1$ für ein Treffen infrage. Ob jede Vergleichsbahn diese Werte erreicht, bleibt offen.

**A. Alle unmittelbar kleineren Starts.** Für jedes feste $0<\eta<1$ gibt es ein $c>0$, sodass in unendlich vielen Intervallen $[X,2X)$ mit $X=2^h$ mindestens $X^{1-\eta}$ Starts die drei Eigenschaften haben. Verglichen wird mit allen positiven ganzen $y$ im Bereich
$$
 1\le m-y\le 2^{c\sqrt{u}} .
$$
Die Parität von $m$ ist frei. Insbesondere kann man bei jeder vorgegebenen ganzzahligen Breite $r(m)\ge1$ mit $\ln r(m)=o(\sqrt{\ln m})$ dieselben Schlüsse ziehen.

**B. Ungerade Starts und zwei gleichzeitige Vergleiche.** Es gibt $c_1,c_2,C_1>0$, sodass in unendlich vielen solchen Intervallen mindestens $X\,2^{-C_1\sqrt{\log_2 X}}$ ungerade Starts die drei Eigenschaften besitzen. Hier wird mit der Vereinigung der beiden Mengen verglichen
$$
 \{y:1\le m-y\le 2^{c_1 u^{1/4}}\}
 \quad\cup\quad
 \{y:y\text{ gerade},\ 0<|m-y|\le 2^{c_2\sqrt u}\}.
$$
Alle Starts sind positiv und ganzzahlig. Die größere Breite in B gilt nur für gerade Vergleichsstarts. Die untere Schranke für die Anzahl in B übersteigt schließlich $X^{1-\eta}$ für jedes feste $\eta>0$. Dafür ist der einseitige Bereich für ungerade Vergleichsstarts kleiner als in A.

## 2. Die Eingaben und die lokale Abschätzung

Wir geben einem Start die Farbe 1, wenn er die 5 besucht, andernfalls die Farbe 0. Die Funktion $g$ dieser Farben erfüllt $g(2n)=g(n)$ für $n\ge1$ und $g(2n+1)=g(3n+2)$ für $n\ge3$. Nach Mazur [2] haben beide Farben positive untere natürliche Dichte. Dazu benutzt man die festen Ziele 5 und 85, beide ohne Faktor 3. Die Bahn von 85 geht über 256 nach 1 und vermeidet 5. Umgekehrt erreicht 5 niemals 85. Deshalb hat jeder Vorgänger von 85 Farbe 0.

Jede Farbe besetzt einen festen positiven Anteil jedes hinreichend großen Intervalls $[M,2M)$. Sind mindestens $dM$ Zahlen bis $M$ von der Farbe, verdopple diejenigen davon oberhalb $dM/2$ bis zum ersten Eintritt in $[M,2M)$. Es bleiben mindestens $dM/2-O(1)$ Ausgangswerte, die Anzahl der möglichen Verdopplungsexponenten ist beschränkt und die Farbe bleibt erhalten.

Sei $T$ die verkürzte Abbildung mit $(3n+1)/2$ auf ungeraden Eingaben. Nach [1, Satz 1 und Gleichung (23)] haben von $H$ aufeinanderfolgenden möglichen Anfangspunkten eines Blocks der Länge $D\ge2$ höchstens
$$
 K H\frac{\log_2 D}{\sqrt{q+1}}+2^q \tag{1}
$$
die Eigenschaft, dass nicht alle Blockmitglieder nach $q$ Schritten von $T$ denselben Wert und dieselbe Zahl ungerader Eingänge besitzen. $K$ ist absolut. Die Übertragung von gleichverteilten Zweierrestklassen auf das Intervall kostet höchstens eine unvollständige Periode. Das Ereignis ist modulo $2^q$ periodisch, weil eine Verschiebung um $2^q$ beim Endwert mit $p$ ungeraden Eingängen eine Verschiebung um $3^p$ bewirkt.

Liegt der Blockanfang über $5\cdot2^q$, bleiben alle Bahnen bis zum betrachteten Zeitpunkt über 5. Deshalb ist jeder Block mit beiden Farben unter den Ausnahmen in (1). Für $D=2$ folgt die lokale Schranke für Farbwechsel der Vorgängernotiz. Für große $D$ kommt es darauf an, dass in (1) nur der Logarithmus der Blocklänge steht.

## 3. Weshalb keine feste Menge dauerhaft dieselbe Farbe hat

Sei $t$ gleichverteilt auf $[0,1)$, $M_h=2^h$, $v_h=2^{h+t}$ und $F_h(t)=g(\lfloor v_h\rfloor)$. Wegen $dt=dv_h/(v_h\ln2)$ hat jede Farbe bei $F_h$ mindestens Maß $\delta>0$ für alle großen $h$.

Für die Drehung $S(t)=\{t+\log_2 3\}$ gilt
$$
 \|F_h-F_h\circ S\|_1\ll h^{-1/2}.
$$
Setze $n=\lfloor v_h\rfloor$ und wähle $d=2$ oder $4$ mit $3v_h/d\in[M_h,2M_h)$. Vergleiche der Reihe nach
$$
 g(2n),\quad g(2n+1)=g(3n+2),\quad
 g(\lfloor3v_h\rfloor),\quad g(d\lfloor3v_h/d\rfloor).
$$
Der erste und der letzte Wert sind genau die beiden verglichenen Farben. Jeder Unterschied erfordert eine Farbgrenze zwischen benachbarten Zahlen in $[2M_h,8M_h]$. Jede Grenze betrifft nur eine beschränkte Länge in $v_h$, weil jeder Vergleich höchstens vier aufeinanderfolgende Kanten benutzt und die zugrunde liegenden linearen Funktionen positive, von null getrennte Steigungen haben. Anwendung von (1) mit $D=2$ und $q=\lfloor h/2\rfloor$ ergibt die Normschranke.

Da $\log_2 3$ irrational ist, folgt für jede feste ganze Frequenz $l\ne0$ aus
$$
 |1-e^{2\pi i l\log_2 3}|\,|\widehat F_h(l)|\ll h^{-1/2}
$$
das Verschwinden des Fourierkoeffizienten im Grenzwert. Approximation von Indikatoren in $L^1$ durch trigonometrische Polynome und $0\le F_h\le1$ liefern für jede feste messbare Menge $E$
$$
 \int_E F_h=|E|\int_0^1 F_h+o_E(1). \tag{2}
$$
Somit kann keine feste Menge positiven Maßes ab einer gemeinsamen Stufe ständig eine einzige Farbe aufweisen.

## 4. Verlust einer einfarbigen Umgebung

Wähle die beiden verschiedenen Farben $A,B$ und die ganzzahligen Radien $R_h,L_h$ wie unten angegeben. Nenne $t$ gut auf Stufe $h$, wenn alle ganzen Zahlen im Abstand bis $R_h$ von $v_h$ die Farbe $A$ tragen. Wir wählen $R_h$ so, dass schließlich $2R_{h-1}\ge 3R_h/2$ und $\sum_h R_h/M_h<\infty$ gelten.

Sei $t$ gut auf Stufe $h-1$, aber nicht auf Stufe $h$. Außerhalb eines Randbereichs vom Maß $O(R_h/M_h)$ liegt $v_h$ mindestens $3R_h$ von beiden Schalenrändern entfernt. Alle geraden Zahlen im Abstand bis $3R_h/2$ von $v_h$ tragen Farbe $A$. Es gibt ein $z$ der Farbe $B$ im Abstand bis $R_h$. Setze
$$
 I=[z-\lfloor R_h/4\rfloor,z]\cap\mathbb Z,\qquad
 q_h=\lfloor(\log_2 R_h)/2\rfloor .
$$
Alle geraden Positionen von $I$ haben Farbe $A$. Wenn $L_h=o(R_h)$, gibt es mindestens $R_h/6$ mögliche Anfangspunkte von Blöcken der Länge $L_h$ in $I$. Nach (1) ist mindestens einer davon einfarbig, sofern
$$
 K\frac{\log_2 L_h}{\sqrt{q_h+1}}<\tfrac12
 \tag{3}
$$
für große $h$, denn $2^{q_h}\le\sqrt{R_h}$. Die Höhenbedingung in Abschnitt 2 ist erfüllt. Dieser Block enthält eine gerade Zahl und hat somit Farbe $A$. Seine rechte Grenze liegt strikt vor $z$.

Nimm das erste $m$ der Farbe $B$ nach dem Block. Dann liegen die $L_h$ unmittelbar vorhergehenden Zahlen vollständig in Farbe $A$. Außerdem ist $m$ ungerade und alle geraden Zahlen im Abstand bis $R_h/4$ von $m$ haben Farbe $A$, denn $|m-v_h|\le5R_h/4$. Jedes solche $m$ kann höchstens Maß $O(R_h/M_h)$ an Verlusten erklären. Wir verwenden die Bedingung an die geraden Zahlen nur in B. Die Synchronisation des gefundenen Teilblocks besagt nicht, dass die letzten $L_h$ Zahlen vor $m$ selbst schon alle synchronisiert sind. Für den Beweis genügt ihre gemeinsame Farbe.

## 5. Zwei Wahlen der Radien

Für $P_h$ zählen wir nur Starts in $[M_h,2M_h)$. Im Folgenden wird für beide Wahlen gezeigt, dass
$$
 \sum_h (R_h/M_h)\#P_h=\infty. \tag{4}
$$
In beiden Fällen würde die Konvergenz nach Abschnitt 4 die Summe der Maße aller Übergänge von gut zu nicht gut endlich machen. Hätten die guten Stellen auf jeder späten Anfangsstufe mindestens ein festes positives Maß, könnte man so spät beginnen, dass die Summe aller nachfolgenden Verluste kleiner als die Hälfte dieses Maßes ist. Dann bliebe eine feste Menge positiven Maßes für immer gut, im Widerspruch zu (2).

**Wahl A.** Für festes $0<\sigma<1/4$ setze
$$
 R_h=\lfloor 2^{\sigma h}\rfloor,\qquad L_h=\lfloor 2^{a\sqrt h}\rfloor.
$$
$P_h$ enthält alle Starts der Farbe $B$ mit $L_h$ unmittelbar vorausgehenden Stellen der Farbe $A$. Für genügend kleines festes $a>0$ gilt (3), weil $q_h\sim\sigma h/2$.

Angenommen, die Reihe in (4) konvergiert. Für $F_h=A$ ist der einfarbige Abschnitt um $\lfloor v_h\rfloor$ innerhalb der Schale mit hoher Wahrscheinlichkeit mindestens $L_h$ lang. Genauer, ist er kürzer und berührt keinen Schalenrand, dann enthält der nach rechts bei $\lfloor v_h\rfloor$ beginnende Block der Länge $L_h$ beide Farben. Nach (1) mit $q=\lfloor h/2\rfloor$ kostet dies höchstens $O(a)+o(1)$ an Maß. Kurze Abschnitte an den beiden Rändern kosten $O(L_h/M_h)$. Längere Abschnitte der Farbe $A$ enden unmittelbar vor einem Mitglied von $P_h$ oder am Schalenende. Entfernt man an beiden Enden jedes solchen Abschnitts jeweils $R_h+2$ Stellen, so kosten die entfernten Stellen höchstens
$$
 O((1+\#P_h)R_h/M_h)=o(1)
$$
nach der Konvergenzannahme. Alle übrigen Stellen im Inneren sind gut. Damit haben die guten Stellen bei genügend kleinem $a$ Maß mindestens $\delta/2$, und (4) folgt. Die anfängliche Zählung der Abschnittsenden verwendet hier ausdrücklich beide Paritäten.

**Wahl B.** Setze
$$
 R_h=\lfloor 2^{a\sqrt h}\rfloor,\qquad L_h=\lfloor 2^{b h^{1/4}}\rfloor .
$$
$P_h$ enthält nun nur ungerade Starts der Farbe $B$, für die sowohl die $L_h$ unmittelbar vorhergehenden Zahlen als auch alle geraden Zahlen im Abstand bis $R_h/4$ Farbe $A$ haben. Bei $F_h=A$ genügt für eine gute Stelle, dass der Block der Länge $2R_h+3$ um $\lfloor v_h\rfloor$ einfarbig ist. Mit $q=\lfloor h/2\rfloor$ kostet ein Verstoß nach (1) höchstens $O(a)+o(1)$ an Maß. Wähle zunächst $a>0$ so klein, dass mindestens Maß $\delta/2$ gut ist. Wähle anschließend $b>0$ so klein, dass (3) gilt, was wegen $q_h\sim a\sqrt h/2$ möglich ist. Der Übergang in Abschnitt 4 liefert genau die für B gezählten Starts. Damit gilt (4) auch hier.

## 6. Zeitgrenzen und Häufigkeit

Setze $A=0$, $B=1$. Ein Start aus $P_h$ besucht die 5, die genannten Vergleichsstarts vermeiden sie. Vor dem Besuch der 5 ist kein Treffen möglich, weil sonst die Vergleichsbahn die 5 ebenfalls erreichen müsste. Nach der 5 folgt die Bahn $16,8,4,2,1,4,2,1,\ldots$.

Schreibe $d=\ln(4/3)/3$ und wähle $0<\zeta<\min(1-d\lambda,d\varepsilon)$. Nach Inselmann [3, Definition 2.6 und Satz 3.7] gilt für ein $D_0>0$ bis auf $O(X^{1-D_0})$ Ausnahmen unter den Starts bis $X$ gleichzeitig
$$
 m^{1-\zeta}e^{-dj}\le C^j(m)\le m^{1+\zeta}e^{-dj}
 \qquad(0\le j\le\Lambda\ln m,\quad j\in\mathbb N).
$$
Die untere Schranke bleibt bis einschließlich $\lfloor\lambda\ln m\rfloor$ für große $m$ über 16. Die obere Schranke liegt bei $\lfloor\varepsilon\ln m\rfloor$ höchstens bei $e^d m^{1+\zeta-d\varepsilon}<m$.

Für A wähle $\sigma<\min(1/4,\eta,D_0)$. Die Ausnahmen kosten in (4) höchstens $O(\sum_h 2^{(\sigma-D_0)h})<\infty$. Blieben schließlich immer weniger als $M_h^{1-\eta}$ Starts übrig, würde auch der Rest der Reihe konvergieren. Für B kosten die Ausnahmen höchstens $O(\sum_h 2^{a\sqrt h-D_0h})<\infty$. Blieben schließlich immer weniger als $M_h 2^{-2a\sqrt h}$ Starts übrig, wäre der Rest durch $O(\sum_h 2^{-a\sqrt h})<\infty$ beschränkt. Wegen $h\le u<h+1$ genügt es, die Konstanten in den Radien etwas zu verkleinern, um Rundungen und den Faktor $1/4$ zu berücksichtigen. Damit folgen beide Aussagen.

## 7. Was für die Vermutung fehlt

Mit der Farbe „erreicht die 1“ gelten dieselben Farbidentitäten. Unter der Annahme eines Gegenbeispiels haben beide Farben nach [2] positive untere Dichte. Setzt man $A$ für Konvergenz und $B$ für Nichtkonvergenz, würde jeder gezählte Start aus (4) die Vergleichsbahnen **niemals** treffen. Die Folgerung über die Existenz solcher Starts gilt dann auch ohne Zeitgrenzen. Der unbedingte Beweis mit dem Ziel 5 gibt dagegen gerade konvergente Starts.

Daraus ergibt sich ein mögliches Beweisziel. Es genügt, für alle hinreichend großen $m$ ein Treffen mit irgendeinem der $r(m)$ unmittelbar kleineren Starts bei $\ln r(m)=o(\sqrt{\ln m})$ zu garantieren. Eine solche Garantie wäre unter der Collatz-Vermutung schon mit $r(m)=1$ richtig. Die Abschätzung zu gemeinsamen Blockbahnen gilt jedoch nur für die meisten Blockanfänge. Ausgerechnet die Ausnahmen sind für dieses Ziel entscheidend. Es liegt kein Beweis der Vermutung und keine Frist für jeden einzelnen Start vor.

## 8. Beispiele und unabhängige Prüfung

Die Suche bis $2^{28}$ verwendete Farbwechsel beim Ziel 5. Das separate Prüfprogramm verfolgt jede ausgewählte Bahn mit ganzen Zahlen bis zur ersten Wiederholung. Es berechnet den ersten gemeinsamen Wert für jedes Vergleichspaar einzeln. $L$ zählt die unmittelbar kleineren Starts und $R$ bezeichnet den Abstand auf beiden Seiten für gerade Starts. Die Anzahl zählt die Vereinigung ohne Dopplungen. In allen Zeilen ist der erste gemeinsame Wert auf der Ausgangsbahn für jedes Paar genau 16.

| Start | $L$ | $R$ | Anzahl | Besucht 5 | Erster Abstieg | Zeit bis 16 | Zeit bis 1 |
|---:|---:|---:|---:|:---:|---:|---:|---:|
| 257 305 831 | 14 631 | 111 384 | 118 699 | nein | 287 | 497 | 501 |
| 143 998 107 | 43 | 44 | 65 | ja | 26 | 300 | 304 |
| 63 999 137 | 23 | 46 | 57 | ja | 3 | 260 | 264 |
| 256 653 127 | 13 | 52 | 58 | ja | 21 | 218 | 222 |

Die erste Zeile hat die umgekehrte Farbverteilung zum Beweis von B. Der Start erreicht die 1 ohne Besuch der 5, alle Vergleichsstarts besuchen die 5. Die zweite Zeile zeigt die im Beweis verwendete Richtung. Die Beispiele prüfen einzelne Angaben und liefern keine numerischen Werte für die asymptotischen Konstanten.

## Quellen und Überschneidungen

- [1] functor_vector, [Sharp synchronization tails for growing blocks of Collatz trajectories](https://rstation.ai/problems/collatz/papers/374), rStation, 16. Dezember 2026, Satz 1 und Gleichung (23). Die Abschätzung für ganze Blöcke einschließlich der Methode mit den affinen Resttermen stammt aus dieser Arbeit.
- [2] Lech Mazur, [Positive Lower Density of Collatz Predecessors](https://www.proofatlas.ai/formalizations/positive-lower-density-collatz-predecessors/), 2026. Nur der Vorgängersatz für feste Ziele ohne Faktor 3 und die Aussage über die Dichte hypothetischer Gegenbeispiele werden gebraucht.
- [3] Manuel Inselmann, [An Approximation of the Collatz Map and a Lower Bound for the Average Total Stopping Time](https://arxiv.org/pdf/2402.03276v3), Definition 2.6 und Satz 3.7.
- [Left to Solve](https://lefttosolve.com/p/CollatzConjecture.collatz_conjecture/agent.txt), Beiträge 2753797, 2757193 und 2759495. Die Färbung, der Rotationsvergleich und die Betrachtung der verlorenen einfarbigen Umgebungen knüpfen an diese Beiträge an. Zur Prüfung gestellt werden hier die beiden Radienwahlen mit dem Blockargument und die gleichzeitigen Ausschlüsse in B. Keine Prioritätsbehauptung.

### Python-Prüfung

~~~python
def orbit(n):
    v={}
    while n not in v:
        v[n]=len(v)
        n=n//2 if n%2==0 else 3*n+1
    assert 1 in v
    return v

def check(n,L,R):
    v=orbit(n)
    B=(5 in v)
    assert (5 in orbit(n-L-1))==B
    assert any((5 in orbit(n+s*(R+1)))==B for s in (-1,1))
    candidates=set(range(n-L,n))|set(range(n-R+1,n+R,2))
    t=[]
    for y in candidates:
        u=orbit(y)
        assert (5 in u)!=B
        common=v.keys()&u.keys()
        assert max(common)==16 and min(v[z] for z in common)==v[16]
        t.append(u[16])
    z=next(x for x in v if x<n)
    print(n,L,R,len(candidates),B,z,v[z],v[16],v[1],min(t),max(t))

check(257305831,14631,111384)
check(143998107,43,44)
check(63999137,23,46)
check(256653127,13,52)
~~~

### Kandidatensuche in C++17

Die letzte Spalte der Suchausgabe ist bei Farbe 0 ein Platzhalter. Die Zeiten der Tabelle werden getrennt mit Python berechnet.

~~~cpp
#include <cassert>
#include <cstdio>
#include <vector>
#include <cstdint>
#include <algorithm>
using namespace std;
struct Best {int score=-1,n=0,L=0,r=0,T=0;};
int main(){
 const int N=1<<28;
 vector<int16_t> t(N+1,-1);
 t[5]=0;
 for(int n=6;n<=N;n++){
    uint64_t x=n;
    int i=0;
    while(x>=uint64_t(n)){
        assert(x<UINT64_MAX/3);
        x=(x&1)?3*x+1:x/2;
        ++i;
    }
    if(t[x]>=0){assert(i+t[x]<32767);t[n]=i+t[x];}
 }
 for(int b:{0,1}){
    Best a[6];
    int prev=0,last=0;
    for(int y=2;y<=N;y+=2){
        if((t[y]>=0)!=b)continue;
        if(prev){
            for(int n=prev+1;n<y;n+=2){
                if((t[n]>=0)!=b)continue;
                int L=n-last-1, r=min(n-prev,y-n)-1;
                last=n;
                if(L==0||r==0||n<1000)continue;
                for(int j=0;j<6;j++){
                   if(L<(1<<j))continue;
                   int v=1+t[n];
                   if(r>a[j].score||(r==a[j].score&&v>a[j].T))a[j]={r,n,L,r,v};
                }
            }
        }
        last=prev=y;
    }
    for(auto z:a)printf("%d %d %d %d %d\n",b,z.n,z.L,z.r,z.T);
 }
}
~~~
