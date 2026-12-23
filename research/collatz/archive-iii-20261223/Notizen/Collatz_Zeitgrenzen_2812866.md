# Collatz-Treffen mit unterschiedlich langen Fristen

**18. Dezember 2026 · [Projektnotiz 2812866](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=2812748) · Informeller Beweis**

Wie viel mehr Zeit braucht eine kleinere Startzahl, um denselben Wert zu besuchen wie eine größere? Für viele Starts zwischen $2^N$ und $2^{N+1}$ erzwingt eine Frist von $N$ Schritten auf der größeren Bahn einen Zeitversatz von mehr als $1{,}69N$ Schritten. Diese Aussage gilt für hinreichend große $N$. Sie lässt offen, ob überhaupt ein Treffen stattfindet.

Die [vorige Rechnung](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=2810378) beendete die Rückwärtsrechnung an einer festen Zeitgrenze. Hier zählen wir stattdessen bis zu einer bestimmten Zahl ungerader Vorgänger. Dort erzwingen wir eine Mindesthöhe und addieren die nötige Zeit für den Aufstieg. Die Abschnitte 2 bis 6 übernehmen die dafür benötigten Argumente mit erweitertem Zeitfenster. Abschnitt 7 enthält die neue Zählung.

## 1. Aussage

Für positive ganze Zahlen sei $C(n)=n/2$ bei geradem $n$ und $C(n)=3n+1$ sonst. Sei $H_2(x)=-x\log_2x-(1-x)\log_2(1-x)$ und

$$
\lambda=\log_2 3,\quad P=1/\lambda,\quad a=1/(1+P),\quad H=H_2(P),\quad A_0=1+2/(\lambda-1).
$$

Für festes $0<\sigma\le1+P$ und ganze $N$ setze $T=\lfloor\sigma N\rfloor$. Definiere $z=z(\sigma)$ und $c=c(\sigma)$ durch

$$
F(z)=(1+z)H_2(P/(1+z))=1-(1-H)a\sigma,\qquad c=1+P+A_0z.
$$

Es gibt genau eine Lösung $0\le z<0{,}04$, denn $F(0)=H$, $F'(z)=-\log_2(1-P/(1+z))>1{,}3$ in diesem Bereich und $H>0{,}949$.

**Satz.** Es gibt eine Konstante $K_\sigma>0$, sodass für alle genügend großen $N$ die Anzahl der $2^N\le n<2^{N+1}$ mit der folgenden Eigenschaft den binären Logarithmus $N-(1-H)aT+O_\sigma(N^{1/3})$ hat. Für **alle** ganzen $0<m<n$, $0\le i\le T$ und $j\ge0$ gilt

$$
C^i(n)=C^j(m)\quad\Longrightarrow\quad j-i>c(\sigma)N-K_\sigma N^{1/3}.
$$

| Fristfaktor $\sigma$ | $c(\sigma)$, abgerundet |
|---:|---:|
| 0,10 | 1,7793932 |
| 0,25 | 1,7644786 |
| 0,50 | 1,7398007 |
| 1,00 | 1,6911131 |
| 1,50 | 1,6433050 |
| $1+P$ | 1,6309297 |

Die Zeilen dürfen verschiedene Mengen von Starts betreffen. Für jeden festen kleineren Faktor als $c(\sigma)$ gilt dieselbe logarithmische Zählformel ohne den Fehlerterm in der Treffbedingung, sofern der Faktor positiv bleibt. Die Obergrenze für die Anzahl folgt jeweils aus dem Ausschluss eines Abstiegs bis $T$ durch $j=0$. Der Satz behauptet keine Optimalität von $c$.

Die [Lean-Aufgabe](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Wikipedia/CollatzConjecture.lean#L53) verlangt das Erreichen der 1 für alle positiven Starts. Der Wert 1 erlaubt null Schritte. Bei der [verkürzten Variante](https://www.erdosproblems.com/1135) werden nur gerade Werte größer als 1 übersprungen und die 1 kehrt nach zwei Schritten zurück. Beide Aussagen sind äquivalent. Aus dem hier betrachteten Zeitversatz folgt keine universelle obere Trefffrist.

Für den Beweis verwenden wir

$$
W=\lceil4T^{1/3}\rceil,\quad k=\kappa=30000W,\quad X=N-k,\quad
B=\lceil a(T-2k)+2W\rceil,\quad L=2N.
$$

Damit gilt $X-B\ge(2a-1)k-2W-1>5997W$. Alle Konstanten in den Abschätzungen dürfen von $\sigma$ abhängen. Insbesondere gilt $N=O_\sigma(T)$.

## 2. Wörter und obere Schranke

Schreibe $S$ für die verkürzte Abbildung. Ein Buchstabe $E$ bedeutet eine gerade Eingabe, also $x\mapsto x/2$. Bei $O$ wird $x\mapsto(3x+1)/2$ angewandt. Die Zeiten im Satz zählen immer gewöhnliche Schritte, also kostet $E$ einen und $O$ zwei Schritte.

Für ein Wort $w$ der Länge $b$ mit $r$ Buchstaben $O$ schreibe

$$
S_w(x)=\frac{3^r x+U(w)}{2^b},\qquad
A(w)=U(w)-3^r.
$$

Dabei ist $S_w$ die formale Anwendung der angegebenen Zweige. Beim Anhängen von $E$ ändern sich $U,A$ nicht. Bei $O$ nach $j$ Buchstaben wird jeder der beiden Zählerzusätze $z$ durch $3z+2^j$ ersetzt. Die Anfangswerte sind $U=0$ und $A=-1$. Für feste ganze Eingabe erzwingt die Ganzzahligkeit des Endwerts das richtige Wort. Eine erste falsche Parität erzeugt einen Zweiernenner, der bei späteren Schritten mit ungeradem Zählermultiplikator nicht verschwinden kann.

Also legt jedes Wort der Länge $b$ genau eine Eingabeklasse modulo $2^b$ fest. Die Zahl der Wörter mit mindestens $Pb+d$ ungeraden Eingaben ist höchstens $2^{Hb-\eta d}$ mit $\eta=\log_2(P/(1-P))\in(0{,}7,1)$. Denn jedes solche Wort hat beim unabhängigen Ziehen von $O$ mit Wahrscheinlichkeit $P$ Gewicht mindestens $2^{-Hb+\eta d}$. Diese Gewichte dienen ausschließlich zum Zählen.

Sei $b=\lfloor aT\rfloor$. Wenn die ersten $b$ verkürzten Schritte mehr als $T$ gewöhnliche Schritte kosten, muss ihre Zahl $r$ von $O$ größer als $T-b\ge Pb$ sein. Andernfalls bleiben bei jedem Start ohne Abstieg bis $T$ alle bis dahin besuchten Werte mindestens $n$. Vorwärts multipliziert jeder ungerade Eingang $x$ zusätzlich zum Faktor $3/2$ mit $1+1/(3x)$. Daher

$$
n\le S^b(n)\le n\,3^r2^{-b}\exp(b/(3n)).
$$

Es folgt $r\ge Pb-O(1)$. Für $aT\le N$ hat jede Eingabeklasse genau $2^{N-b}$ Vertreter. Somit liefert die Zahl aller Starts ohne Abstieg die obere Schranke $2^{N-(1-H)aT+O(1)}$ für die ersten beiden Anwendungen.

## 3. Auswahl für die untere Schranke

Wir haben $B<T$ und $L>B$ für große $T$.

Wähle $n=2^kq-1$ für ungerade $q$ im Intervall $[2^X,2^{X+1})$. Dann liegt $n$ im gewünschten Block und $S^i(n)=2^{k-i}3^iq-1$ für $0\le i\le k$. Die nächsten $B$ Eingaben bilden ein mit $E$ beginnendes Wort.

Nach den ersten $k$ ungeraden Eingaben ergibt das Wort $w$ den Wert

$$
Y=(3^{k+r}q+A(w))/2^b.
$$

Somit bestimmt jedes Wort eine Klasse von $q$ modulo $2^b$. Sie ist genau dann ungerade, wenn der erste Buchstabe $E$ ist. Verschiedene Wörter gleicher Länge geben verschiedene Klassen. Insbesondere gibt es für festes $A$, $r$ und $b$ höchstens ein Wort.

### 3.1 Zuerst eine Quelle mit kontrollierter Abweichung wählen

Wir betrachten Quellwörter der Länge $B$ mit erstem Buchstaben $E$. In jedem Anfang der Länge $b$ soll die Zahl $r$ der $O$ die Bedingung $|r-Pb|\le W$ erfüllen. Es gibt mindestens $2^{HB-2W}$ solche Wörter für große $T$.

Zum Nachweis verwenden wir die Bernoulli-Gewichte aus Abschnitt 2. Nach dem erzwungenen $E$ teilen wir in volle Blöcke der Länge $M=\lfloor W^2/16\rfloor$ und einen Rest. Zu Beginn eines Blocks sei die Abweichung vom Erwartungswert höchstens $W/4$ im Betrag. Wir verlangen, dass die zentrierte Summe im Block am Ende in $[0,W/4]$ oder $[-W/4,0]$ liegt, jeweils in Richtung null bezüglich der bisherigen Abweichung. Das bringt uns wieder in den Bereich $[-W/4,W/4]$.

Nach dem zentralen Grenzwertsatz ist die Wahrscheinlichkeit des gewünschten einseitigen Intervalls für große $W$ größer als $3/8$, da die standardisierte Intervalllänge gegen $1/\sqrt{P(1-P)}\ge2$ strebt. Nach der Maximalungleichung von Kolmogorow überschreiten die zentrierten Teilsummen innerhalb eines Blocks den Betrag $W/2$ mit Wahrscheinlichkeit höchstens $MP(1-P)/(W/2)^2\le1/16$. Die gemeinsame Erfolgswahrscheinlichkeit pro Block beträgt daher bedingt auf den bisherigen Erfolg mindestens $1/4$. Im Rest genügt die Maximalbedingung allein.

Es gibt höchstens $W/4+O(1)$ volle Blöcke, weil $B<T\le W^3/64$. Einschließlich des ersten $E$ beträgt die Gesamtwahrscheinlichkeit mindestens $2^{-W}$ für große $T$. Jedes zugelassene Wort hat Gewicht höchstens $2^{-HB+W}$. Die behauptete Anzahl folgt.

### 3.2 Endstücke der Quelle prüfen

Für einen beliebigen zusammenhängenden Abschnitt $w$ der Länge $t$ des Quellwortes mit $r$ ungeraden Eingaben gilt $|r-Pt|\le4W$. Dasselbe gilt für alle seine Endstücke. Nach der Rekursion für $U$ ist

$$
U(w)=\sum_{j:w_j=O} 2^j 3^{\#O\text{ nach Position }j},
$$

bei Nummerierung ab 0. Somit $U(w)\le 2^{t+8W}$ für große $T$, weil jeder Summand höchstens $2^{t-1+4\lambda W}$ beträgt. Außerdem $\lambda r\ge t-7W$.

Verwirf ein Quellwort, wenn es einen solchen Abschnitt $w$ und ein beliebiges Wort $v$ gleicher Länge mit $p>Pt+100W$ ungeraden Eingaben gibt, so dass

$$
U(w)\equiv U(v)\pmod{3^r}.
$$

Für festes $t$ gibt es höchstens $2^{Ht-70W}$ Kandidaten für $v$. Für feste $v,r$ lassen die beiden gerade gezeigten Schranken höchstens $2^{16W}$ mögliche Werte von $U(w)$ zu. Jeder bestimmt mit $r,t$ das Wort $w$. Der übrige Teil des Quellworts hat insgesamt mindestens $P(B-t)-4W$ ungerade Eingaben. Nach Zusammenfügen der beiden äußeren Teile gibt es höchstens $2^{H(B-t)+10W}$ Möglichkeiten. Summation über Positionen, Längen und $r$ kostet nur ein Polynom in $T$. Der Verlust ist also höchstens $\operatorname{poly}(T)2^{HB-44W}$.

### 3.3 Erst danach die Zahl ungerader Eingaben maximieren

Zu jedem verbleibenden Quellwort $w_0$ mit $R_0$ ungeraden Eingaben wählen wir unter **allen** Wörtern der Länge $B$ mit demselben $A$ ein Wort $w_*$ mit maximaler Zahl $R$ ungerader Eingaben. Auch dieses beginnt mit $E$, da $A$ ungerade ist. Jeder Anfang von $w_*$ ist bei gleicher Länge und gleichem $A$ maximal. Sonst könnten wir ihn ersetzen, den Rest des Wortes beibehalten und $R$ vergrößern. Pro ausgewähltem Wort gibt es höchstens $B+1$ Quellen, weil $A$ und $R_0$ die Quelle bestimmen. Somit erhalten wir mindestens $2^{HB-2W-O(\log T)}$ ausgewählte Wörter. Jedes liefert genau $2^{X-B}$ Werte von $q$.

Das ausgewählte Wort muss nicht selbst im Bereich $|r-Pb|\le W$ bleiben. Entscheidend ist die folgende Übertragung. Sei $Y_*$ der tatsächliche Endwert nach dem anfänglichen Lauf und dem Wort $w_*$. Sei $s$ das Endstück der Quelle von Länge $t$ mit $r_s$ ungeraden Eingaben. Es gilt

$$
2^tY_*\equiv U(s)\pmod{3^{r_s}}.
$$

Denn $2^B Y_*=3^{k+R}q+A(w_0)$ und $R\ge R_0\ge r_s$. Die Rekursion für $U$ liefert $U(w_0)\equiv 2^{B-t}U(s)\pmod{3^{r_s}}$. Man kann durch $2^{B-t}$ teilen. Also enthält **jedes** tatsächlich bei $Y_*$ endende Wort der Länge $t\le B$ höchstens $Pt+100W$ ungerade Eingaben. Bei mehr ungeraden Eingaben wäre die Kongruenz aus Abschnitt 3.2 erfüllt und die Quelle verworfen worden.

Betrachte einen Anfang der Länge $b$ von $w_*$ mit $r$ ungeraden Eingaben. Da $R\ge R_0\ge PB-W$ und der verbleibende Teil höchstens $P(B-b)+100W$ ungerade Eingaben hat, gilt

$$
r\ge Pb-101W.
$$

Für jedes Vergleichswort der Länge $t\le b$, das beim Endwert dieses Anfangs endet, hängen wir die verbleibenden $B-b$ Buchstaben an. Das verlängerte Wort endet bei $Y_*$. Ist $p_t$ die ursprüngliche Zahl ungerader Eingaben des Vergleichsworts, so folgt

$$
p_t+R-r\le P(t+B-b)+100W,\qquad
p_t\le Pt+r-Pb+101W. \tag{S}
$$

Der Zusatz $r-Pb$ kann groß sein. Er wird in der Wachstumsabschätzung auf beiden Seiten mitgeführt.

## 4. Zeitversatz und Höhe beim Rückwärtsrechnen

Die ausgewählten Starts fallen bis $T+1$ nicht unter $n$. Während der ersten $k$ ungeraden Eingaben folgt das aus der expliziten Formel in Abschnitt 3. Danach kosten die ausgewählten $B$ Buchstaben mindestens $(1+P)B-W>T-2k+1$ Schritte. Bis dahin gilt an jeder Grenze der verkürzten Schritte $\lambda r-b\ge-101\lambda W$ und $A(w)\ge-1$ für den jeweiligen Anfang. Der vorherige Faktor $(3/2)^k$ überwiegt daher. Zwischenwerte nach Verdreifachung sind sogar größer als der folgende Endwert.

Betrachte ein beliebiges Treffen der beiden Bahnen mit $i\le T$. Entferne gemeinsame letzte Schritte, solange beide unmittelbaren Vorgänger gleich sind. Dadurch ändert sich $j-i$ nicht. Beginne danach die Vergleichsbahn beim letzten Wert unter $n$ bis zu diesem Treffen neu. Alle nachfolgenden Eingaben bis zum Treffen sind mindestens $n$, und der neue Start ist mindestens $(n-1)/3$. Wenn beim Neubeginn $s_0$ Schritte wegfallen, wird der Zeitunterschied um $s_0$ kleiner. Eine untere Schranke für den neuen Zeitunterschied gilt also auch für den ursprünglichen. Ein Wert zum neuen Index $j-i-D$ ist genau der Wert zum entsprechenden ursprünglichen Index, da beim Zurückübersetzen $s_0$ addiert wird. Wir verwenden fortan die verkürzten Zeiten und den neuen Start unter den bisherigen Bezeichnungen.

Richte das Treffen so aus, dass beide Bahnen an der Grenze zwischen zwei verkürzten Schritten stehen. Bei $i\le2k$ genügt gegebenenfalls eine Halbierung bis zur nächsten solchen Grenze auf der größeren Bahn. Der Wert $S^I(n)$ mit $I\le k$ kann auf der kleineren Bahn kein ausgelassener Zwischenwert sein, denn bei $I=0$ ist er ungerade und bei $I>0$ gleich 2 modulo 3. Bei $i>2k$ haben beide Bahnen unmittelbare Vorgänger. Sie sind verschieden und haben daher unterschiedliche Parität. Nach einer Halbierung stehen beide Bahnen an einer Grenze, mit verschiedenen letzten Buchstaben. Bezeichne die ausgerichteten Zeiten mit $i_*,j_*$. Es gilt $i_*\le T+1$ und $j_*-i_*=j-i$.

### Das Beobachtungsfenster

Kehre auf der kleineren Bahn vom ausgerichteten Treffpunkt aus $R$ gewöhnliche Schritte um und schreibe $D=R-i_*$. Der betrachtete Wert hat genau den gesuchten Index $j-i-D$. Wir benötigen nur $D\le L$, also $R\le T+1+L=O_\sigma(T)$, selbst wenn $j$ beliebig groß ist. Wir enden beim Start der kleineren Bahn oder am letzten verkürzten Schritt mit $D\le L$.

Sei $K$ die Zahl ungerader Eingaben auf der größeren Bahn bis zum ausgerichteten Treffpunkt, $h'$ die Zahl der ungeraden Eingaben unter den bisher umgekehrten Schritten. An einer Grenze verkürzter Schritte gilt

$$
\log_2\frac{C^{j-i-D}(m)}n
=D+(1+\lambda)(K-h')+O(T/n). \tag{A}
$$

Tatsächlich beträgt der binäre Wachstumslogarithmus für $s$ ungerade Eingaben bei $t$ gewöhnlichen Schritten $(1+\lambda)s-t$ bis auf den Korrekturfaktor aus Abschnitt 2. Die Eingaben sind auf beiden Teilstücken mindestens $(n-1)/3$. Die Differenz der beiden Wachstumslogarithmen liefert (A). Insbesondere ist die gewünschte Höhe an jeder solchen Grenze mit $D\ge \kappa/4-1$ und $h'\le K$ gesichert. Um auch den Fall eines vorherigen Erreichens von $m$ auszuschließen, untersuchen wir den Beginn des Rückwegs genauer.

### Späte Treffen mit $i>2k$

Der gemeinsame Endwert ist $Y$ aus Abschnitt 3 für einen Anfang $w$ der Länge $b$ mit $r$ ungeraden Eingaben. Hier ist $K=k+r$ und $i_*=2k+b+r$. Erreicht der Rückweg den Start der kleineren Bahn innerhalb des Fensters nach $u$ verkürzten Schritten mit $s$ ungeraden Eingaben, gilt wegen $m<n$

$$
\lambda s-u\ge(\lambda-1)k+\lambda r-b-1. \tag{1}
$$

Denn der Korrekturfaktor ist höchstens $\exp(O(T/n))$. Bei $u<b$ läge der Start bereits im Fenster, weil $u+s-i_*<2b-i_*\le b\le B<L$. Dann ergäbe (S) die Schranke $\lambda s-u\le\lambda r-b+101\lambda W$, im Widerspruch zu (1). Also können wir mindestens die letzten $b$ Schritte umkehren. Diese liegen wegen $2b-i_*<L$ im Fenster.

Sei $v$ das letzte Wort der Länge $b$ auf der kleineren Bahn, mit $p$ ungeraden Eingaben. Dann $p\le r+101W<K$. Unmittelbar vor $v$ steht

$$
3^{K-p}q+y,\qquad y=(A(w)-U(v))/3^p\in\mathbb Z.
$$

Jedes Endstück von $v$ erfüllt (S). Damit ist $U(v)\le2^{\lambda r+162W}$ nach der Summenformel. Dasselbe gilt für $U(w)$, denn auch die Endstücke von $w$ selbst erfüllen (S). Folglich gilt für $y\ne0$

$$
\log_2 |y|\le\lambda(r-p)+164W.
$$

Bei $y=0$ sind bis zum Start nur noch inverse Verdopplungen möglich, weil das Hauptglied durch 3 teilbar ist. Bis zum Fensterende gilt dann $h'=p$ und damit (A) mit $h'\le K$. Beim Erreichen von $m$ im Fenster wäre $s=p$ und $u\ge b$, im Widerspruch zu (1). Bei $y=-1$ haben wir $A(v)=A(w)$, also wegen der maximalen Auswahl $p\le r$. Gleichheit würde $v=w$ erzwingen. Folglich $d=r-p>0$ und die kleinere Bahn erreicht vor $v$ den Wert $3^{k+d}q-1$. Diesen Fall behandeln wir in Abschnitt 5.

### Der verbleibende Rest

Sei $y>0$ oder $y\le-2$. Wenn das Fenster vor dem $K$-ten inversen $O$ endet und der Start noch nicht erreicht ist, gilt (A) im gesamten untersuchten Bereich mit $h'\le K$. Andernfalls kehren wir bis zum $K$-ten inversen $O$ oder bis zum früher erreichten Start um. Seien $u_0$ die Gesamtzahl der umgekehrten verkürzten Schritte und $h$ die Zahl ihrer ungeraden Vorgänger. Im zweiten Fall ist $u_0=u$ und $h=s<K$, im ersten $h=K$. Weil $p<K$, wurden bereits alle $b$ Schritte von $v$ umgekehrt. Auf dem Rest $y$ wirken danach $E:y\mapsto2y$ und $O:y\mapsto(2y-1)/3$. Vor jeder noch benötigten Division enthält der Hauptterm den Faktor 3. Der Rest bleibt ganzzahlig und von null verschieden. Bezeichne seinen letzten Wert mit $Y_0$.

Setze $J=r-p\ge-101W$. Wir zeigen in allen noch zu behandelnden Fällen

$$
\log_2|Y_0|\le u_0-\lambda h+\lambda r-b+0{,}1k. \tag{2}
$$

Für positives $y$ folgt dies direkt. Die $u_0-b$ zusätzlichen inversen Schritte mit $h-p$ ungeraden Vorgängern multiplizieren den Wert höchstens mit $2^{u_0-b}3^{p-h}$. Für negatives $y$ setze $Z=\log_2(-y)$.

**Fall A mit $Z\le\max(W,J)$.** Bei $O$ geht der Betrag $z$ in $(2z+1)/3$ über. Für $z\ge10$ ist der Faktor höchstens $7/10<1/\sqrt2$. Der Fall $z=4$ führt zu 3, danach sind nur Verdopplungen möglich. Der Fall $z=7$ muss außer am Anfang aus 10 durch $O$ entstanden sein. Das Paar $10\to7\to5$ hat genau den Faktor $1/2$. Kleinere zulässige Beträge als 4 gibt es nicht, da $z\equiv1\pmod3$ nötig ist und der Betrag mindestens 2 bleibt. Somit

$$
\begin{aligned}
\log_2|Y_0|&\le Z+u_0-b-\tfrac32(h-p)+O(1)\\
&\le u_0-\lambda h+\lambda r-b+
(\lambda-1{,}5)k+\max(W,J)-1{,}5J+O(1).
\end{aligned}
$$

In der zweiten Zeile wird $h\le k+r$ verwendet. Wegen $J\ge-101W$ ist der zusätzliche Ausdruck höchstens $0{,}085k+153W+O(1)<0{,}1k$ für große $T$.

**Fall B mit $Z>\max(W,J)$.** Beim inversen $O$ beträgt der Faktor $(2/3)(1+1/(2z))$. Zum binären Logarithmus kommt ein Fehler von höchstens $1/z$ hinzu. Nur die $h-p\le k+J\le k+Z$ ungeraden Vorgänger tragen zu diesem Fehler bei. Bei lauter verschiedenen besuchten Beträgen ist seine Summe $O(\log T)$.

Die Beträge laufen rückwärts unter der deterministischen Abbildung $R_-(z)=z/2$ für gerade und $(3z-1)/2$ für ungerade $z$. Bei einer Wiederholung ist der Anfangsbetrag periodisch. Das folgt durch Vorwärtsiteration vom wiederholten Wert zum Anfangsbetrag. Nach Verlassen dieses Zyklus in Rückwärtsrichtung können sich Werte nicht wiederholen. Ist die kleinste Periode kürzer als $Z$, so ist jeder Zykluswert größer als $2^{(2-\lambda)Z}$, da er den Anfangsbetrag $2^Z$ in weniger als $Z$ Schritten mit Vorwärtsfaktor höchstens $3/2$ erreicht. Der gesamte Fehler auf dem Zyklus ist dann $o(1)$.

Hat der Zyklus Länge $\ell\ge Z$, dann enthält jede volle Runde mindestens $\ell/\lambda$ ungerade Eingaben. Tatsächlich hat eine Runde mit $f$ solchen Eingaben Vorwärtsfaktor höchstens $3^f/2^\ell$, und die Rückkehr zum Start verlangt mindestens 1. Folglich wird jeder zum Fehler beitragende Wert höchstens $O(1+k/Z)$ Mal verwendet. Die harmonische Summe über die verschiedenen Werte ergibt für den Gesamtfehler

$$
O((1+k/W)\log T)=o(k).
$$

Mit der Schranke für $|y|$ folgt (2), weil $164W+o(k)<0{,}1k$. Hier wird keine Vermutung über die Existenz weiterer negativer Zyklen vorausgesetzt.

Würde der Start mit $s<K$ im Fenster erreicht, so wäre $h=s$ und $u_0=u$. Wegen $|Y_0|\ge1$ ergäbe (2) den Widerspruch $\lambda s-u\le\lambda r-b+0{,}1k$ zu (1).

Am $K$-ten inversen $O$ setze $g=u_0-b-k$. Der erreichte Wert ist

$$
x=2^{k+g}q+Y_0.
$$

Aus (2) folgt $\log_2|Y_0|\le g-(\lambda-1)k+0{,}1k\le g-k/3$. Somit gilt

$$
1\le |Y_0|\le2^{g-k/3},\qquad g\ge k/3. \tag{4}
$$

An dieser Stelle ist $D=u_0+K-i_*=g$. Der Wert $x$ ist größer als $n$.

## 5. Drei Ausgangspunkte der weiteren Rückwärtsrechnung

Im Fenster sind nur diejenigen Schritte noch offen, die nach einem der folgenden Ausgangspunkte liegen. Wenn das Fenster schon vorher endet, greifen die Schranken aus Abschnitt 4.

**Fall 1.** Für $i\le2k$ setze $d=0$ und $I=i_*/2=K$. **Fall 2.** Für $i>2k$ und $y=-1$ setze $d=r-p$ und $I=k+d$. In beiden Fällen erreicht die kleinere Bahn $S^I(M)$ mit $M=2^d(n+1)-1$. Im zweiten Fall werden zuvor die $b$ Schritte von $v$ umgekehrt. Bis einschließlich der nächsten $I$ umgekehrten Schritte bleibt $h'\le K$, da im zweiten Fall $p+I=K$. Der Start kann nicht vor Abschluss dieses Abschnitts liegen, denn $S^I(M)+1=(3/2)^I(M+1)$ und $S(x)+1\le(3/2)(x+1)$ bei $m<M$.

Kehre die letzten $I$ verkürzten Schritte vor dem Erreichen von $S^I(M)$ um. Bei $e$ geraden Eingaben ergibt sich

$$
x=3^eM+x_0,\qquad x_0=3^e-1-z,\qquad 0\le x_0<3^e.
$$

Zum Nachweis rechne in der Koordinate Wert plus eins. Die inversen Operationen sind $u\mapsto2u-1$ und $u\mapsto2u/3$. Der Hauptterm $(3/2)^I(M+1)$ bleibt ganzzahlig, da $2^I$ den Wert $M+1$ teilt und nie mehr als $I$ Divisionen durch 3 nötig sind. Der davon abgezogene Rest $z$ entsteht aus 0 durch $e$ Operationen $z\mapsto2z+1$ und beliebig viele ganzzahlige Operationen $z\mapsto2z/3$. Es gilt $0\le z\le2^e-1$. Insbesondere ergibt $e=0$ den Wert $x=M$ und $e=1$ den Wert $x=3M+1$.

Hier gilt $D=d-e$. Im ersten Fall folgt dies aus $2I-e-i_*=-e$, im zweiten aus $b+p+2I-e-i_*=d-e$. Außerdem ist $x\ge n$.

**Fall 3.** In (4) nehmen wir $x=2^d(n+1)+Y_0$ mit $d=g$, $e=0$. Auch hier ist $D=d-e$. Für jedes $d$ gibt es höchstens $2^{d+1}$ mögliche Werte von $Y_0$. Damit erfassen wir die verschiedenen vorausgehenden Teilstücke gemeinsam.

### Die Höhe wird durch die Zahl der ungeraden Vorgänger bestimmt

Von $x$ aus rechnen wir in der ursprünglichen Koordinate rückwärts. Nach $t$ weiteren Buchstaben mit $s'$ ungeraden Vorgängern entsteht $v_t=(2^t x-V)/3^{s'}$. Der Wert $V$ startet bei 0, verdoppelt sich bei jedem Schritt und erhält bei $O$ zusätzlich $3^{s'}$ mit dem bisherigen $s'$. Von jetzt an bezeichnet $h=s'-e$ einen neuen Index. Es gilt in allen drei Fällen

$$
D=t+h+d,\qquad
\log_2(v_t/n)=t+d-\lambda h+O(T/n)=D-(1+\lambda)h+O(T/n). \tag{5}
$$

Die erste Gleichung folgt aus $D=d-e$ am Ausgangspunkt und den $t+s'$ zusätzlichen gewöhnlichen Schritten. Die zweite folgt durch Vorwärtsrechnung zum Wert $x=3^e2^d n(1+O(1/n))$. Vorherige Eingaben sind mindestens $(n-1)/3$.

**Ein notwendiger Stopp beim Erreichen des Starts.** Betrachte die erste Stelle mit

$$
t+d<\lambda h. \tag{6}
$$

Setze $h_0=\lfloor PX\rfloor$. Dann gilt $\lambda h_0<X$, da keine positiven Potenzen von 2 und 3 gleich sind. Wir betrachten zunächst nur $h\le h_0$. Wenn die Vergleichsbahn im Fenster bis zum Start $m$ zurückverfolgt wird, ohne $h_0$ zu erreichen, muss (6) spätestens bei $m$ eingetreten sein. Andernfalls wäre $2^{t+d}/3^h>1$ am Start, denn $x\ge n>m$ erzwingt $t>0$. Für $h\ge0$ beträgt die Lücke mindestens $3^{-h}$, bei $h<0$ mindestens 1. Diese Lücke von mindestens $2^{-X}$ übersteigt den Fehler $O(T/n)$ in (5), da $N-X=k$. Dies widerspricht $m<n$.

Der Index $h$ beginnt bei $-e$ und nimmt pro Buchstabe um null oder eins zu. Wenn Abschnitt 6 alle ersten Unterschreitungen bis einschließlich $h_0$ ausschließt, muss daher jede Vergleichsbahn mit normalisiertem $j-i\le L$ durch $h_0$ laufen. In den Fällen von Abschnitt 4, in denen kein Ausgangspunkt erreicht wird, ist ein solcher Start im Fenster bereits ausgeschlossen.

**Eine Restklasse pro Wort und Parameterwahl.** Die Ganzzahligkeit liefert $x\equiv V2^{-t}\pmod{3^{s'}}$. Für $h>0$ bestimmen in den ersten beiden Fällen die unteren $e$ ternären Stellen $x_0$ und die übrigen $h$ bestimmen $M$ und damit $q$ modulo $3^h$. Im dritten Fall bestimmt das Wort für festes $Y_0,d$ ebenfalls nur eine Klasse von $q$ modulo $3^h$. Alle Parameter außer den zusätzlichen Resten $Y_0$ haben im Fenster nur polynomiell viele Möglichkeiten in $T$.

## 6. Zählen der unerwünschten Rückwärtswege

Als Masse einer einzelnen Klasse modulo $3^h$ bezeichnen wir $3^{-h}$. Summen von Massen bilden obere Schranken, auch bei Überlappungen.

### Kleine Moduln mit $\lambda h\le\kappa/10$

Für jedes ausgewählte binäre Wort läuft $q$ über $2^{X-B}$ Werte in einer arithmetischen Folge mit Schrittweite $2^B$. Eine Klasse hat darin höchstens den relativen Anteil $3^{-h}(1+2^{\kappa/10-(X-B)})$. Die Korrektur verschwindet gleichmäßig.

Wir zählen hier nur die ersten strikten Unterschreitungen aus (6). Für die ersten beiden Fälle gilt die folgende Rechnung.

Die Stoppwörter für feste $e,d$ sind präfixfrei. Gib $O$ das Gewicht $3/4$ und $E$ das Gewicht $1/4$. Das Produktgewicht ist $3^{s'}/4^t$. Wegen (6) gilt

$$
3^{-h}<4^{-d}3^{-e}\frac{3^{s'}}{4^t}.
$$

Die Produktgewichte einer präfixfreien Menge summieren sich zu höchstens 1.

- Bei $d=0,e=0$ liefert das einzelne $O$ die Klasse $3\mid q$ mit Masse $1/3$. Die übrigen Wörter beginnen mit $E$ und kosten höchstens $1/4$. Darin ist das Stoppwort $EOO$ mit Gewicht $9/64$ enthalten. Es kostet höchstens $1/9$, also dürfen wir $9/64$ abziehen und $1/9$ addieren.
- Bei $e=1$ muss der erste Buchstabe $E$ sein, weil $x=3M+1$ keinen ungeraden inversen Vorgänger hat. Für $d=0$ ergibt das höchstens $1/12$. Für $e\ge2$ ist die Summe bei $d=0$ höchstens $\sum_{e\ge2}3^{-e}=1/6$.
- Für $d>0$ sind die Fälle $3\mid q$ bereits abgedeckt. Bei $e=0$ erfordert ein anfängliches $O$ die Teilbarkeit von $M+1$ durch 3 und scheidet damit aus. Bei $e=1$ gilt dieselbe Einschränkung wie zuvor. Insgesamt genügt $\sum_{d\ge1}4^{-d}(1/4+1/12+1/6)=1/6$.

Die Summe beträgt höchstens $1-17/576$. Im dritten Fall gilt für jedes feste $d,Y_0$ dieselbe Gewichtsrechnung mit $e=0$, also höchstens $4^{-d}$. Wegen (4) kosten die zusätzlichen Fälle zusammen höchstens $\sum_{d\ge k/3}2^{d+1}4^{-d}=o(1)$. Somit überlebt mindestens der Anteil $17/576-o(1)$ der ausgewählten Starts diesen Teil der Zählung.

### Größere Moduln mit $\kappa/10<\lambda h<X$

Hier kommt der zusätzliche Ausschluss ins Spiel. Wir zählen **alle** Rückwärtsanfänge im Fenster mit

$$
t+d\le\lambda h+\kappa/400. \tag{7}
$$

Damit sind auch sämtliche ersten Unterschreitungen in diesem Bereich erfasst. Bei festen Parametern hat ein solches Wort mindestens $h$ Buchstaben $O$. Sein Bernoulli-Gewicht ist wenigstens $P^h(1-P)^{\lambda h+\kappa/400-d-h}$. Die Zahl der Wörter ist folglich höchstens

$$
2^{H\lambda h+1{,}44\kappa/400}(1-P)^d,
$$

denn $-\log_2(1-P)<1{,}44$. Selbst der Faktor $2^{d+1}$ für die Zusatzreste ist bis auf eine Konstante abgedeckt, weil $2(1-P)<1$.

Für $\lambda h\le X-B$ zählen wir innerhalb jedes binären Wortes. Der ausgeschlossene Anteil ist höchstens ein Polynom in $T$ mal $2^{-(1-H)\kappa/10+1{,}44\kappa/400}$. Der Exponent liegt unter $-40W$.

Für $\lambda h>X-B$ betrachten wir die unteren $b_0=\lfloor X-\lambda h\rfloor$ binären Stellen von $q$. Eine Klasse modulo $3^h$ liefert im Gesamtintervall höchstens $2^{b_0+1}+1$ Kandidaten mit ungerader Schrittweite. Jeder Rest modulo $2^{b_0}$ tritt daher höchstens dreimal auf. Ein zugelassener Anfang der Länge $b_0$ hat mindestens $Pb_0-101W$ ungerade Eingaben. Nach Abschnitt 2 gibt es höchstens $2^{Hb_0+101W}$ mögliche Reste. Die Anzahl ausgesonderter Werte von $q$ ist somit höchstens

$$
\operatorname{poly}(T)2^{HX+103W+1{,}44\kappa/400}.
$$

Gegenüber $2^{X-B+HB-2W-O(\log T)}$ ist dies vernachlässigbar. Der Abstand der Exponenten vor den logarithmischen Fehlern ist mindestens $(1-H)(X-B)-106W-1{,}44\kappa/400>80W$. Hier genügt $X-B\ge5997W$. Die zusätzlichen Verluste ändern also den positiven verbleibenden Anteil aus dem Abschnitt über kleine Moduln nur um $o(1)$.

## 7. Zusätzliche Zählung beim Erreichen von $h_0$

Die ersten beiden Ausschlüsse lassen für große $N$ mindestens einen festen positiven Anteil der ausgewählten Starts übrig. Wir zählen jeden weiteren Ausschluss gegenüber der ursprünglichen Auswahl. Unabhängigkeit der Ausschlüsse ist nicht erforderlich.

Bestimme $Z$ aus $F(Z)=1-(1-H)B/X$. Wegen $0<B<X$ ist $0<Z<0{,}04$. Setze $u=P/(1+Z)$, also $0{,}60<u<0{,}64$. Bei $h=h_0$ verwerfen wir jetzt alle Rückwärtsanfänge mit

$$
t+d\le(1+Z)X-10W.
$$

Für feste Parameter haben die Wörter $h_0+e$ ungerade Buchstaben. Da sich ihre Bernoulli-Gewichte zu höchstens 1 summieren, ist ihre Zahl höchstens

$$
\begin{aligned}
u^{-h_0-e}(1-u)^{h_0+e-t}
&\le 2u^{-PX}(1-u)^{PX-(1+Z)X+10W+d}\\
&\le 2^{X-(1-H)B-10W+1}(1-u)^d.
\end{aligned}
$$

In der ersten Zeile nutzen wir $h_0+e>PX-1$ und $(1-u)/u<1$. Der Faktor 2 deckt die Abrundung ab, da $u/(1-u)<2$. Die zweite Zeile folgt aus der Gleichung für $Z$ und $1-u<1/2$. In der Kurznotiz ist der Faktor 2 bereits absorbiert, weil $2(1-u)^{10W}\le 2^{-10W}$ für $1-u<0{,}4$ und $W\ge1$.

Wegen $3^{h_0}>2^X/3$ enthält jede Restklasse höchstens vier Kandidaten. In Fall 3 ist $2^{d+1}(1-u)^d\le2$. Der Verlust ist also höchstens

$$
\operatorname{poly}(T)2^{X-(1-H)B-10W}.
$$

Es bleiben mindestens $2^{X-(1-H)B-3W}$ Starts. Betrachte einen solchen Start und ein normiertes Treffen mit $j-i\le L$. Nach Abschnitt 5 wird $h_0$ erreicht. An dieser Stelle gilt mit $Q=ZX-10W$ nach (5)

$$
D=t+d+h_0>(1+P)X+Q-1,\qquad
\log_2(v_t/n)>Q-1.
$$

Die kleinere Bahn läuft von $m$ in $s=j-i-D$ gewöhnlichen Schritten bis $v_t$. Unter $s$ Schritten sind höchstens $(s+1)/2$ ungerade Eingaben. Jede vollständige Kombination aus ungeradem Schritt und Halbierung vergrößert den Wert plus eins höchstens um den Faktor $3/2$. Für einen letzten ungepaarten Schritt genügt der zusätzliche Faktor 2. Daher gilt

$$
v_t\le2(3/2)^{(s+1)/2}(m+1)\le2(3/2)^{(s+1)/2}n.
$$

Somit ist $s>2(Q-2)/(\lambda-1)-1$. Addition liefert

$$
j-i>(1+P)X+A_0ZX-50W
$$

für große $N$. Diese Schranke ist kleiner als $2N$, gilt also auch für längere Zeitversätze. Das Entfernen gemeinsamer Schritte und die Verlegung des kleineren Starts konnten den Zeitversatz nur verringern.

Es gilt $B/X=a\sigma+O_\sigma(W/N)$, also nach der Ableitung von $F$ auch $Z=z+O_\sigma(W/N)$. Wegen $X=N-O(W)$ und $B=aT+O(W)$ folgen die behauptete Zeitgrenze und die untere Schranke für die Anzahl. Abschnitt 2 liefert die obere Schranke.

## 8. Kontrolle und offene Frage

Bei $\sigma=1+P$ ist $z=0$. Die Verbesserung des linearen Faktors verschwindet dort. Damit bleibt der Fall offen, in dem die größere Bahn einen Wert sehr früh und die kleinere ihn erst kurz vor Ende der gemeinsamen Frist erreicht. Auch der Nachweis eines späteren Treffens für jeden Start fehlt.

Das folgende Python-Programm schließt die Tabellenwerte rational ein. Die Zeile mit $\sigma=0$ kontrolliert zusätzlich den rechtsseitigen Grenzwert. Der Reihenrest für $2\operatorname{artanh}$ wird geometrisch abgeschätzt. Die Entropie fällt bei den verwendeten Argumenten oberhalb $1/2$. Damit genügen die beiden Intervallenden. Diese Rechnung prüft die Konstanten. Eine Lean-Verifikation des Satzes steht aus.


```python
from fractions import Fraction as F
def logbounds(x):
    z=(x-1)/(x+1)
    assert 0 < x and abs(z)<F(2,3)
    v=sum(2*z**(2*i+1)/(2*i+1) for i in range(32))
    w=2*abs(z)**65/(65*(1-z*z))
    return v-w,v+w
def low(x):
    a=logbounds(x)[0]
    return a/logbounds(F(2))[int(a>=0)]
def high(x):
    b=logbounds(x)[1]
    return b/logbounds(F(2))[int(b<0)]
l,u=F('1.58496250072115'),F('1.58496250072116')
assert l<low(F(3))<=high(F(3))<u
p,P=1/u,1/l
def Hlo(x):return -x*high(x)-(1-x)*high(1-x)
def Hhi(x):return -x*low(x)-(1-x)*low(1-x)
assert p/F('1.04')>F('0.60') and P<F('.64')
for sigma,z0,c0 in [('0','03585676003','17893815'),('.1','03359646493','17793932'),('.25','03022136306','17644786'),('.5','02463689152','17398007'),('1','01361915955','16911131'),('1.5','00280047088','16433050')]:
    s=F(sigma)
    z=F(int(z0),10**11)
    q=z+F(1,10**11)
    assert (1+z)*Hhi(p/(1+z)) < 1-(1-Hlo(P))*s/(1+p)
    assert (1+q)*Hlo(P/(1+q)) > 1-(1-Hhi(p))*s/(1+P)
    c=F(int(c0),10**7)
    assert c<1+p+(1+2/(u-1))*z
    assert 1+P+(1+2/(l-1))*q<c+F(1,10**7)
    print(sigma, float(z), float(c))
```
