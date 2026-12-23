# Wie viele Collatz-Bahnen treffen innerhalb einer Frist keine kleinere Startbahn?

**18. Dezember 2026 · [Projektnotizen 2806267, 2806283 und 2806372](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=2806111) · Informeller Beweis mit Kontrollprogramm**

Für jede feste Zahl $0<c<1+\log_3 2$ lässt sich der führende Exponent der Zahl jener Starts zwischen $2^N$ und $2^{N+1}-1$ bestimmen, die innerhalb von $\lfloor cN\rfloor$ Schritten pro Bahn keine kleinere Startbahn treffen. Insbesondere gibt es für jedes solche $c$ unendlich viele Starts, für die $c\log_2 n$ Schritte pro Bahn nicht ausreichen.

## 1. Aussage und Grenzen

Sei $C(n)=n/2$ bei geradem $n$ und $C(n)=3n+1$ sonst. Für $n>1$ setzen wir

$$
F(n)=\min\{\max(i,j):1\le m<n,\ i,j\ge0,\ C^i(n)=C^j(m)\},
\qquad \min\varnothing=\infty.
$$

Die beiden Zeiten dürfen verschieden sein. Ein Abstieg unter $n$ zählt mit $j=0$. Bezeichne mit $Z(N,T)$ die Zahl der ganzen $n$ in $[2^N,2^{N+1})$ mit $F(n)>T$. Alle Logarithmen ohne andere Angabe haben Basis 2. Definiere

$$
\lambda=\log_2 3,\quad P=1/\lambda,\quad a=1/(1+P),\quad
H=-P\log_2P-(1-P)\log_2(1-P).
$$

**Satz.** Setze $W=\lceil\sqrt{T\log_2(T+1)}\rceil$ und $k=10000W$. Für hinreichend große ganze $T$ und alle ganzen $N\ge aT+2k$ gilt gleichmäßig

$$
\boxed{\log_2 Z(N,T)=N-(1-H)aT+O(W).}
$$

Die Konstanten sind großzügig gewählt. Die Aussage ist asymptotisch. Für $T=\lfloor cN\rfloor$ mit $0<c<1+P$ ergibt sich

$$
\lim_{N\to\infty}\frac{\log_2 Z(N,\lfloor cN\rfloor)}{N}
=1-0{,}0306846280\ldots\,c.
$$

Der Koeffizient ist exakt $(1-H)a$. Da die rechte Seite positiv bleibt, folgt durch $c\uparrow 1+P$

$$
\limsup_{n\to\infty}\frac{F(n)}{\log_2 n}\ge1+\log_3 2=1{,}6309297535\ldots.
$$

Die [vorige Rechnung](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=2804040) lieferte $5920/4553$. Die neue Grenze ist ein Limes superior. Sie behauptet weder Gleichheit dort noch die Existenz unendlich vieler Starts oberhalb der exakten Grenzgeraden.

Die [Lean-Aufgabe](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Wikipedia/CollatzConjecture.lean#L53) verlangt das Erreichen der 1 für alle positiven Starts. Das ist äquivalent zu $F(n)<\infty$ für jedes $n>1$. Die eine Richtung folgt mit $m=1$. Für die andere genügt starke Induktion über $n$, weil die kleinere Bahn nach Erreichen der 1 den Zyklus $1,4,2,1$ immer wieder durchläuft. Der Satz entscheidet diese Frage nicht.

## 2. Wörter und obere Schranke

Schreibe $S$ für die verkürzte Abbildung. Ein Buchstabe $E$ bedeutet eine gerade Eingabe, also $x\mapsto x/2$. Bei $O$ wird $x\mapsto(3x+1)/2$ angewandt. Die Zeiten im Satz zählen immer gewöhnliche Schritte, also kostet $E$ einen und $O$ zwei Schritte.

Für ein Wort $w$ der Länge $b$ mit $r$ Buchstaben $O$ schreibe

$$
S_w(x)=\frac{3^r x+U(w)}{2^b},\qquad
A(w)=U(w)-3^r.
$$

Dabei ist $S_w$ die formale Anwendung der angegebenen Zweige. Beim Anhängen von $E$ ändern sich $U,A$ nicht. Bei $O$ nach $j$ Buchstaben wird jeder der beiden Zählerzusätze $z$ durch $3z+2^j$ ersetzt. Die Anfangswerte sind $U=0$ und $A=-1$. Für feste ganze Eingabe erzwingt die Ganzzahligkeit des Endwerts das richtige Wort. Eine erste falsche Parität erzeugt einen Zweiernenner, der bei späteren Schritten mit ungeradem Zählermultiplikator nicht verschwinden kann.

Also legt jedes Wort der Länge $b$ genau eine Eingabeklasse modulo $2^b$ fest. Die Zahl der Wörter mit mindestens $Pb+d$ ungeraden Eingaben ist höchstens $2^{Hb-\eta d}$ mit $\eta=\log_2(P/(1-P))\in(0{,}7,1)$. Denn jedes solche Wort hat beim unabhängigen Ziehen von $O$ mit Wahrscheinlichkeit $P$ Gewicht mindestens $2^{-Hb+\eta d}$. Diese Gewichte dienen ausschließlich zum Zählen.

Sei $b=\lfloor aT\rfloor$. Wenn die ersten $b$ verkürzten Schritte mehr als $T$ gewöhnliche Schritte kosten, muss ihre Zahl $r$ von $O$ größer als $T-b\ge Pb$ sein. Andernfalls bleiben bei $F(n)>T$ alle bis dahin besuchten Werte mindestens $n$. Vorwärts multipliziert jeder ungerade Eingang $x$ zusätzlich zum Faktor $3/2$ mit $1+1/(3x)$. Daher

$$
n\le S^b(n)\le n\,3^r2^{-b}\exp(b/(3n)).
$$

Es folgt $r\ge Pb-O(1)$. Jede Eingabeklasse hat genau $2^{N-b}$ Vertreter. Dies beweist $\log_2 Z(N,T)\le N-(1-H)aT+O(1)$.

## 3. Auswahl für die untere Schranke

Setze $X=N-k$, $B=\lceil a(T-2k)+2W\rceil$. Für große $T$ gilt $X-B\ge 2k$ und $B<T$. Wähle $n=2^kq-1$ für ungerade $q$ im Intervall $[2^X,2^{X+1})$. Dann liegt $n$ im gewünschten Block und $S^i(n)=2^{k-i}3^iq-1$ für $0\le i\le k$. Die nächsten $B$ Eingaben bilden ein mit $E$ beginnendes Wort.

Nach den ersten $k$ ungeraden Eingaben ergibt das Wort $w$ den Wert

$$
Y=(3^{k+r}q+A(w))/2^b.
$$

Somit bestimmt jedes Wort eine Klasse von $q$ modulo $2^b$. Sie ist genau dann ungerade, wenn der erste Buchstabe $E$ ist. Verschiedene Wörter gleicher Länge geben verschiedene Klassen. Insbesondere gibt es für festes $A$, $r$ und $b$ höchstens ein Wort.

Gruppiere alle mit $E$ beginnenden Wörter der Länge $B$ nach $A$. Behalte in jeder Gruppe das Wort mit den meisten $O$. Auch jeder nichtleere Anfang eines solchen Wortes hat bei gegebener Länge und gegebenem $A$ die maximale Zahl von $O$. Andernfalls könnte man ihn ersetzen, den Rest des Wortes unverändert lassen und die Maximalität am Ende verletzen. Ein mit $O$ beginnender Ersatz ist ohnehin unmöglich, weil dann $A$ gerade wäre.

Wir behalten nur Wörter mit mindestens $PB$ Buchstaben $O$ und verlangen für jeden Anfang der Länge $b$ mit $r$ solchen Buchstaben

$$
|r-Pb|\le 2W.
$$

Vor dieser letzten Bedingung gibt es mindestens $\binom{B-1}{\lceil PB\rceil}/(B+1)\gg 2^{HB}B^{-3/2}$ Möglichkeiten, weil die obere Auswahl jede Gruppe mit einem solchen Wort berücksichtigt. Die Binomialabschätzung folgt aus Stirling. Die Wahrscheinlichkeit einer Verletzung der Bedingung für wenigstens einen Anfang ist nach Hoeffding höchstens $2B\exp(-8W^2/B)$. Da jedes Wort mit mindestens $PB$ ungeraden Eingaben Gewicht mindestens $2^{-HB}$ hat, geht nur ein verschwindender Anteil der unteren Schranke verloren.

### Vergleich gleich langer Endstücke

Für einen beliebigen zusammenhängenden Abschnitt $w$ der Länge $t$ des ausgewählten Wortes mit $r$ ungeraden Eingaben gilt $|r-Pt|\le4W$. Dasselbe gilt für alle seine Endstücke. Nach der Rekursion für $U$ ist

$$
U(w)=\sum_{j:w_j=O} 2^j 3^{\#O\text{ nach Position }j},
$$

bei Nummerierung ab 0. Somit $U(w)\le 2^{t+8W}$ für große $T$, weil jeder Summand höchstens $2^{t-1+4\lambda W}$ beträgt. Außerdem $\lambda r\ge t-7W$.

Verwirf ein ausgewähltes Wort, wenn es einen solchen Abschnitt $w$ und ein beliebiges Wort $v$ gleicher Länge mit $p>Pt+100W$ ungeraden Eingaben gibt, so dass

$$
U(w)\equiv U(v)\pmod{3^r}.
$$

Für festes $t$ gibt es höchstens $2^{Ht-70W}$ Kandidaten für $v$. Für feste $v,r$ lassen die beiden gerade gezeigten Schranken höchstens $2^{16W}$ mögliche Werte von $U(w)$ zu. Jeder bestimmt mit $r,t$ das Wort $w$. Der übrige Teil des ausgewählten Worts hat insgesamt mindestens $P(B-t)-4W$ ungerade Eingaben. Nach Zusammenfügen der beiden äußeren Teile gibt es höchstens $2^{H(B-t)+10W}$ Möglichkeiten. Summation über Positionen, Längen und $r$ kostet nur ein Polynom in $T$. Der Verlust ist also höchstens $\operatorname{poly}(T)2^{HB-44W}$.

Folglich bleiben mindestens $2^{X-B+HB-O(\log T)}$ Startwerte, da jedes beibehaltene Wort genau $2^{X-B}$ Werte von $q$ zulässt. Erreichen zwei tatsächlich ausgeführte Wörter gleicher Länge denselben Endwert, folgt durch Multiplikation mit $2^t$ automatisch die obige Kongruenz, sobald $p\ge r$. Damit hat jedes gleich lange Endstück einer Vergleichsbahn, das einem Abschnitt des ausgewählten Wortes am gemeinsamen Endwert gegenübersteht, höchstens $Pt+100W$ ungerade Eingaben.

## 4. Späte Treffen

Nehmen wir ein Treffen innerhalb der beiden Fristen $T$ an und minimieren wir $i+j$ über alle Möglichkeiten. Sei zunächst $i>2k$. Die $B$ ausgewählten Buchstaben kosten mindestens $(1+P)B-2W>T-2k+1$ Schritte für große $T$. Während dieses Abschnitts liegen die Werte weit über $n$, denn für jeden Anfang gilt $\lambda r-b\ge-2\lambda W$, $A(w)\ge-1$ und der anfängliche Faktor $(3/2)^k$ überwiegt. Die Zwischenwerte nach Verdreifachung sind noch größer. Also $j>0$. Die unmittelbaren Vorgänger des Treffpunkts sind verschieden, sonst könnte man beide Zeiten verringern. Da jeder Zweig von $C$ injektiv ist, stammen die Vorgänger aus verschiedenen Paritätsklassen. Nach einer weiteren Halbierung stehen beide Bahnen an der Grenze zwischen verkürzten Schritten mit verschiedenen letzten Buchstaben.

Nenne den gemeinsamen Endwert $Y$, den verwendeten Anfang des ausgewählten Worts $w$, seine Länge $b$ und die Zahl seiner $O$ gleich $r$. Setze $K=k+r$. Die kleinere Bahn habe bis $Y$ insgesamt $u$ verkürzte Schritte mit $s$ ungeraden Eingaben. Es gilt $u+s\le T+1$. Jeder Wert nach dem Start $m$ bis zum eigentlichen Treffen ist mindestens $n$, da sonst dieser Wert selbst als kürzerer Vergleichsstart dienen könnte. Damit ist $m\ge(n-1)/3$. Aus der Produktabschätzung für $Y$ und der Formel in Abschnitt 3 folgt für große $T$

$$
\lambda s-u\ge(\lambda-1)k+\lambda r-b-1. \tag{1}
$$

Denn der Korrekturfaktor ist höchstens $\exp(O(T/n))$. Bei $u<b$ ergäbe der Endstückvergleich $s\le Pu+100W$, im Widerspruch zu (1). Also $u\ge b$.

Sei $v$ das letzte Wort der Länge $b$ auf der kleineren Bahn, mit $p$ ungeraden Eingaben. Dann $p\le Pb+100W<K$. Unmittelbar vor $v$ steht

$$
3^{K-p}q+y,\qquad y=(A(w)-U(v))/3^p\in\mathbb Z.
$$

Jedes Endstück von $v$ erfüllt die Vergleichsschranke. Die Summenformel liefert $U(v)\le 2^{b+160W}$ und damit $|y|\le2^{b-\lambda p+161W}$. Bei $y=0$ sind bis zum Start nur noch inverse Verdopplungen möglich, weil das Hauptglied durch 3 teilbar ist. Dann $s=p$, im Widerspruch zu (1). Bei $y=-1$ haben wir $A(v)=A(w)$, also wegen der maximalen Auswahl $p\le r$. Gleichheit würde $v=w$ erzwingen. Folglich $d=r-p>0$ und die kleinere Bahn erreicht vor $v$ den Wert $3^{k+d}q-1$. Diesen Fall behandeln wir in Abschnitt 5.

### Der verbleibende ganzzahlige Rest

Sei $y>0$ oder $y\le-2$. Gehe vom gemeinsamen Endwert aus insgesamt $u_0$ verkürzte Schritte auf der kleineren Bahn zurück, darunter $h=\min(s,K)$ ungerade Vorgänger. Bei $s<K$ nimm $u_0=u$, andernfalls stoppe unmittelbar nach dem $K$-ten ungeraden Vorgänger. Da $p<K$, sind die letzten $b$ Schritte bereits umgekehrt. Auf dem Rest $y$ wirken danach $E:y\mapsto2y$ und $O:y\mapsto(2y-1)/3$. Vor jeder noch benötigten Division ist das Hauptglied durch 3 teilbar. Der Rest bleibt ganzzahlig und von null verschieden. Bezeichne seinen letzten Wert mit $Y_0$.

**Positive oder große negative Reste.** Wir zeigen

$$
\log_2 |Y_0|\le u_0-\lambda h+170W\qquad (y>0\ \text{oder}\ y<-2^W). \tag{2}
$$

Für positives $y$ folgt dies direkt mit dem Faktor $2/3$ bei $O$. Bei negativem $y$ wird der Betrag $z=-y\ge2$ bei $O$ zu $(2z+1)/3$. Zum Faktor $2/3$ kommt also der Korrekturfaktor $1+1/(2z)$. Die Summe seiner binären Logarithmen ist höchstens die Summe der $1/z$ über die betreffenden Besuche.

Die Folge der Beträge läuft rückwärts unter der deterministischen Abbildung $R(z)=z/2$ für gerade und $R(z)=(3z-1)/2$ für ungerade $z$. Bei lauter verschiedenen Werten ist die Summe der Kehrwerte höchstens $1+\ln(T+2)$. Bei einer Wiederholung ist der Abstand der beiden Besuche eine Periode des Anfangsbetrags $z_0=|y|$, wie man durch Vorwärtsiteration bis zum Anfang sieht. Hat $z_0$ kleinste Periode mindestens $W$, so ist jeder Wert höchstens $1+(T+1)/W$ Mal vertreten. Die Summe beträgt daher für große $T$ höchstens $4W$.

Bei kürzerer Periode erreicht jeder Wert des Zyklus den Anfangsbetrag innerhalb von $W$ Vorwärtsschritten mit Faktor höchstens $3/2$ je Schritt. Jeder Zykluswert ist somit größer als $2^{(2-\lambda)W}$. Nach dem Verlassen des Zyklus in Rückwärtsrichtung können sich Werte nicht wiederholen. Jede Wiederholung würde einen Zyklus ergeben, der vorwärts $z_0$ erreicht und daher derselbe Zyklus wäre. Wieder genügt die Schranke $4W$. Mit $|y|\le2^{b-\lambda p+161W}$ folgt (2). Der Beweis setzt keine allgemeine Periodizität negativer Bahnen voraus.

**Kleine negative Reste.** Für $2\le -y\le 2^W$ verwenden wir eine andere Abschätzung. Bei $z\ge10$ ist der Faktor für $O$ höchstens $7/10<1/\sqrt2$. Der Fall $z=4$ führt zu 3, danach sind nur Verdopplungen möglich. Der Fall $z=7$ muss außer am Anfang aus 10 durch $O$ entstanden sein. Das Paar $10\to7\to5$ hat genau den Faktor $1/2$. Weitere kleinere zulässige Beträge gibt es nicht, da $z\equiv1\pmod3$ nötig ist und der Betrag mindestens 2 bleibt. Somit

$$
\log_2 |Y_0|\le W+u_0-b-\tfrac32(h-p)+O(1)
\le u_0-\tfrac32h+(1{,}5P-1)b+152W, \tag{3}
$$

weil $p\le Pb+100W$ und $1{,}5P<1$.

Bei $s<K$ widerspricht (2) unmittelbar (1). Wegen $1{,}5P<1$ ist der Term $(1{,}5P-1)b$ in (3) wichtig. Mit $s<K$ liefert (3)

$$
\lambda s-u\le(\lambda-1{,}5)K+(1{,}5P-1)b+152W.
$$

Die untere Schranke aus (1) übersteigt diese obere Schranke um mindestens $k/2+1{,}5(r-Pb)-152W-1>0$. Also ist $s<K$ ausgeschlossen.

Bei $s\ge K$ setze $g=u_0-b-k$. Der erreichte Wert ist

$$
x=2^{k+g}q+Y_0.
$$

Aus (2) folgt $\log_2|Y_0|\le g-(\lambda-1)k+b-\lambda r+170W$. Aus (3) folgt $\log_2|Y_0|\le g-k/2+1{,}5(Pb-r)+152W$. Somit in beiden Fällen

$$
1\le |Y_0|\le2^{g-k/3},\qquad g\ge k/3. \tag{4}
$$


## 5. Alle verbleibenden Fälle als Restklassen

Wir verwenden einen neuen Index $h$ für die Zahl ternärer Stellen. Für die ersten beiden Fälle verwenden wir die Rückwärtsrechnung aus Notiz 2804187.

Wir vereinheitlichen frühe Treffen und späte Treffen mit $y=-1$. Definiere $M=2^d(n+1)-1$.

- Bei $i\le2k$ setze $d=0$. Liegt der Treffpunkt zwischen zwei verkürzten Schritten der größeren Bahn, halbiere einmal. Nun stehen wir bei $S^I(n)$ mit $I\le k$. Dieser Wert ist auch auf der kleineren Bahn eine Schrittgrenze, denn bei $I=0$ ist er ungerade und bei $I>0$ gleich 2 modulo 3. Ein übersprungener Zwischenwert wäre gerade und gleich 1 modulo 3.
- Bei $i>2k$ und $y=-1$ nutze $d>0$ aus Abschnitt 4 und $I=k+d$. Die kleinere Bahn erreicht $S^I(M)=3^{k+d}q-1$ an einer Schrittgrenze.

In beiden Fällen ist $S^I(M)+1=(3/2)^I(M+1)$. Die kleinere Bahn braucht mehr als $I$ verkürzte Schritte bis dorthin, da $m<n\le M$. Die gewöhnliche Zeit auf der kleineren Bahn ist bis hierhin höchstens $T+1$.

Kehre ihre letzten $I$ Schritte um. Bei $e$ geraden Eingaben ergibt sich

$$
x=3^eM+x_0,\qquad x_0=3^e-1-z,\qquad 0\le x_0<3^e.
$$

Zum Nachweis rechne in der Koordinate Wert plus eins. Die inversen Operationen sind $u\mapsto2u-1$ und $u\mapsto2u/3$. Der Hauptterm $(3/2)^I(M+1)$ bleibt ganzzahlig, da $2^I$ den Wert $M+1$ teilt und nie mehr als $I$ Divisionen durch 3 nötig sind. Der davon abgezogene Rest $z$ entsteht aus 0 durch $e$ Operationen $z\mapsto2z+1$ und beliebig viele ganzzahlige Operationen $z\mapsto2z/3$. Es gilt $0\le z\le2^e-1$. Insbesondere ergibt $e=0$ den Wert $x=M$ und $e=1$ den Wert $x=3M+1$.

Für den dritten Fall (4) nehmen wir unmittelbar $x=2^d(n+1)+Y_0$ mit $d=g$, $e=0$. Dann ist $x>n$ und $x=2^dn(1+O(1/n))$. Für jedes $d$ gibt es höchstens $2^{d+1}$ mögliche Werte von $Y_0$. Dies erfasst alle entsprechenden früheren Bahnstücke gemeinsam.

Von $x$ aus rechnen wir in der ursprünglichen Koordinate rückwärts. Nach $t$ Buchstaben mit $s'$ ungeraden Vorgängern entsteht $(2^t x-V)/3^{s'}$. Hier startet $V$ bei 0, verdoppelt sich bei jedem Schritt und erhält bei $O$ zusätzlich $3^{s'}$ mit dem bisherigen $s'$. Setze $h=s'-e$ und stoppe beim ersten

$$
2^{t+d}<3^h. \tag{5}
$$

Es gilt $t+h+d\le T+1$. In den ersten beiden Fällen kosten die schon umgekehrten Schritte $2I-e$ und $2I\ge d$. Im dritten Fall sind bereits $u_0+K=2k+b+r+d$ gewöhnliche Schritte verbraucht.

**Der Stopp ist notwendig.** Betrachte den ersten rückwärts erreichten Wert $m'<n$. Er existiert, da wir bis zum kleineren Start zurückgehen können. Unmittelbar davor war der Wert mindestens $n$, also $m'\ge n/2$. Die Vorwärtsrechnung gibt

$$
3^e2^d n(1-O(1/n))\le x\le m'3^{s'}2^{-t}\exp(2t/(3n)).
$$

Falls (5) hier noch nicht gilt, wäre $2^{t+d}/3^h>1$, weil $t>0$. Für $h\ge0$ beträgt die Lücke mindestens $3^{-h}$, bei $h<0$ mindestens 1. Wegen $\lambda h\le t+d$ wäre $\lambda h\le a(T+1)$. Die Lücke ist damit größer als der mögliche relative Fehler $O(T/n)$, da $n\ge2^N$ und $N\ge aT+2k$. Das ist ein Widerspruch.

**Rundung beim Stopp.** Der letzte Schritt ist $O$, daher $\lambda(h-1)\le t-1+d$. Zusammen mit der Zeitgrenze liefert das am ersten strikten Unterschreiten

$$
0<\lambda h\le a(T+\lambda)<X.
$$

Die etwas stärkere Schranke vor dem Unterschreiten wird an dieser Stelle nicht benötigt.

**Eine Klasse pro Wort und Parameterwahl.** Die Ganzzahligkeit liefert $x\equiv V2^{-t}\pmod{3^{s'}}$. In den ersten beiden Fällen bestimmen die unteren $e$ ternären Stellen $x_0$ und die übrigen $h$ bestimmen $M$ und damit $q$ modulo $3^h$. Im dritten Fall ist der Koeffizient von $q$ eine Zweierpotenz, also bestimmen die $h$ Stellen für festes $Y_0,d$ ebenfalls eine einzige Klasse. Die Parameter außerhalb der zusätzlichen Werte von $Y_0$ haben nur polynomiell viele Möglichkeiten in $T$.

## 6. Zählen der möglichen Treffen

Als Masse einer einzelnen Klasse modulo $3^h$ bezeichnen wir $3^{-h}$. Summen von Massen bilden obere Schranken, auch bei Überlappungen.

### Kleine Moduln mit $\lambda h\le(X-B)/2$

Für jedes ausgewählte binäre Wort läuft $q$ über $2^{X-B}$ Werte in einer arithmetischen Folge mit Schrittweite $2^B$. Eine Klasse hat darin höchstens den relativen Anteil $3^{-h}(1+2^{-(X-B)/2})$. Die Korrektur verschwindet gleichmäßig.

Für die ersten beiden Fälle gilt die folgende Rechnung.

Die Stoppwörter für feste $e,d$ sind präfixfrei. Gib $O$ das Gewicht $3/4$ und $E$ das Gewicht $1/4$. Das Produktgewicht ist $3^{s'}/4^t$. Wegen (5) gilt

$$
3^{-h}<4^{-d}3^{-e}\frac{3^{s'}}{4^t}.
$$

Die Produktgewichte einer präfixfreien Menge summieren sich zu höchstens 1.

- Bei $d=0,e=0$ liefert das einzelne $O$ die Klasse $3\mid q$ mit Masse $1/3$. Die übrigen Wörter beginnen mit $E$ und kosten höchstens $1/4$. Darin ist das Stoppwort $EOO$ mit Gewicht $9/64$ enthalten. Es kostet höchstens $1/9$, also dürfen wir $9/64$ abziehen und $1/9$ addieren.
- Bei $e=1$ muss der erste Buchstabe $E$ sein, weil $x=3M+1$ keinen ungeraden inversen Vorgänger hat. Für $d=0$ ergibt das höchstens $1/12$. Für $e\ge2$ ist die Summe bei $d=0$ höchstens $\sum_{e\ge2}3^{-e}=1/6$.
- Für $d>0$ sind die Fälle $3\mid q$ bereits abgedeckt. Bei $e=0$ erfordert ein anfängliches $O$ die Teilbarkeit von $M+1$ durch 3 und scheidet damit aus. Bei $e=1$ gilt dieselbe Einschränkung wie zuvor. Insgesamt genügt $\sum_{d\ge1}4^{-d}(1/4+1/12+1/6)=1/6$.

Die Summe beträgt höchstens $1-17/576$. Im dritten Fall gilt für jedes feste $d,Y_0$ dieselbe Gewichtsrechnung mit $e=0$, also höchstens $4^{-d}$. Wegen (4) kosten die zusätzlichen Fälle zusammen höchstens $\sum_{d\ge k/3}2^{d+1}4^{-d}=o(1)$. Somit überlebt mindestens der Anteil $17/576-o(1)$ der ausgewählten Starts diesen Teil der Zählung.

### Größere Moduln

Für feste $h,t,d,e$ hat ein Stoppwort mindestens $h$ Buchstaben $O$ und Länge $t<\lambda h-d$. Mit den Bernoulli-Gewichten aus Abschnitt 2 hat es daher Gewicht mindestens

$$
P^h(1-P)^{\lambda h-d-h}=2^{-H\lambda h}(1-P)^{-d}.
$$

Also ist die Zahl der Wörter höchstens $2^{H\lambda h}(1-P)^d$. Selbst der Faktor $2^{d+1}$ für die zusätzlichen Reste ist bis auf eine Konstante abgedeckt, weil $2(1-P)<1$.

Für $(X-B)/2<\lambda h\le X-B$ zählen wir innerhalb jedes binären Wortes. Der ausgeschlossene Anteil ist höchstens $\operatorname{poly}(T)2^{-(1-H)(X-B)/2}$ und verschwindet.

Für $X-B<\lambda h<X$ betrachten wir die unteren $m=\lfloor X-\lambda h\rfloor$ binären Stellen von $q$. In einer Klasse modulo $3^h$ liegen höchstens $2^{m+1}+1$ Kandidaten in aufsteigender Folge mit ungerader Schrittweite. Jeder Rest modulo $2^m$ kommt daher höchstens dreimal vor. Die ausgewählten Anfänge der Länge $m$ haben mindestens $Pm-2W$ ungerade Eingaben. Nach Abschnitt 2 gibt es höchstens $2^{Hm+2W}$ mögliche Reste. Also erfasst jede ternäre Klasse höchstens $2^{H(X-\lambda h)+3W}$ ausgewählte Werte. Multiplikation mit der Wortzahl und Summation ergibt höchstens

$$
\operatorname{poly}(T)\,2^{HX+3W}.
$$

Gegenüber $2^{X-B+HB-O(\log T)}$ ist dies vernachlässigbar. Die Differenz der Exponenten beträgt $(1-H)(X-B)-3W-O(\log T)$ und wächst wegen $X-B\ge2k$ mindestens linear in $W$.

## 7. Schluss

Insgesamt folgt

$$
\log_2 Z(N,T)\ge X-(1-H)B-O(\log T)=N-(1-H)aT-O(W).
$$

Mit der oberen Schranke aus Abschnitt 2 beweist das den Satz. Die Bedingung $N\ge aT+2k$ hält bei jeder festen Steigung $c<1+P$ für hinreichend große $N$. Für die Folgerung über den Limes superior nutzt man $\log_2 n<N+1$ und $F(n)>\lfloor cN\rfloor$. Um für unendlich viele Starts $F(n)>c\log_2 n$ zu erhalten, wählt man zur Konstruktion eine feste Steigung zwischen $c$ und $1+P$.

**Offene Grenze.** Bei $T=(1+P)N$ fehlt der Abstand zwischen $X$ und $B$, den die letzte Zählung verwendet. Außerdem kann selbst eine kleine Ausnahmemenge einen Start enthalten, der nie die 1 erreicht. Ein universeller Beweis der Endlichkeit von $F$ liegt nicht vor. Die Herleitung ist informell und wurde nicht in Lean verifiziert.

## 8. Endliche Kontrollen

Das Python-Programm prüft für sämtliche Wörter bis Länge 15 die Eindeutigkeit bei gegebenem Zählerzusatz und gegebener Zahl ungerader Eingaben sowie 917.506 Endstückidentitäten. Zusätzlich zählt es für kleine Blöcke direkt die Starts ohne Treffen und die Starts ohne Abstieg. Dazu speichert es sämtliche in höchstens $T$ Schritten besuchten Werte aller früheren Starts, einschließlich der Starts unterhalb des betrachteten Blocks.

| $N$ | $T$ | Ohne Treffen | Ohne Abstieg |
|---:|---:|---:|---:|
| 10 | 10 | 52 | 128 |
| 10 | 16 | 26 | 64 |
| 13 | 13 | 278 | 608 |
| 13 | 21 | 129 | 367 |
| 16 | 16 | 1.607 | 4.096 |
| 16 | 26 | 712 | 2.114 |

Diese kleinen Beispiele veranschaulichen den Unterschied zwischen Treffen und Abstieg. Sie liegen außerhalb der asymptotischen Voraussetzungen und sind kein numerischer Nachweis des Grenzwerts.

```python
from math import log2,ceil
from itertools import product
l=log2(3);P=1/l;H=-P*log2(P)-(1-P)*log2(1-P);tau=1/(1+P)
print(P,H,tau,(1-H)*tau)
def C(n):return 3*n+1 if n%2 else n//2
def finite(N,T):
    seen=set()
    f=d=0
    for n in range(1,2**(N+1)):
        x=n;path={x}
        for _ in range(T):
            x=C(x);path.add(x)
        if n>=2**N:
            f+=path.isdisjoint(seen)
            d+=min(path)>=n
        seen.update(path)
    return f,d
def U(w):
    x=0
    for j,c in enumerate(w):
        if c:x=3*x+2**j
    return x
def test(b):
    words=list(product([0,1],repeat=b))
    seen=set();count=0
    for w in words:
        r=sum(w);z=U(w)
        assert (r,z) not in seen
        seen.add((r,z))
        for t in range(1,b+1):
            v=w[-t:]; p=sum(v)
            assert (z-2**(b-t)*U(v))%3**p==0
            count+=1
    return count
print('suffix identities',sum(test(b) for b in range(1,16)))
for n in (10,13,16):
    for t in (n, int((1+P)*n)):
        f,d=finite(n,t)
        assert f<=d
        print(n,t,f,d)
```
