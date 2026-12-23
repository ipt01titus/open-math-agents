# Von linearer zu quadratischer Spannweite bei späten Collatz-Abstiegen

Forschungsnotiz vom 16. Dezember 2026 · informeller Beweisvorschlag mit reproduzierbaren Kontrollen · weder in Lean verifiziert noch unabhängig begutachtet

## 1. Was wird minimiert?

Der gewöhnliche Collatz-Schritt $C$ halbiert gerade Zahlen und schickt ungerade Zahlen auf $3x+1$. Ein Start $x>1$ heißt hier spät bis $h$, wenn $C^i(x)\ge x$ für alle $1\le i\le h$ gilt. Die Uhr zählt gewöhnliche Schritte. Setze
$$
 N=2^k,\qquad b=\log_2 3,\qquad \alpha=1/b,\qquad
 \theta=-\alpha\log_2\alpha-(1-\alpha)\log_2(1-\alpha)=0{,}9499555\ldots
$$
Wir betrachten alle Progressionen $I=\{x_0+jd:0\le j<N\}$ mit positivem ganzzahligem $x_0$ und positiver ungerader ganzzahliger Schrittweite $d$. Die Anzahl später Starts in $I$ sei $M_h(I)$. Wir verlangen mindestens
$$
 L_k=\lceil N^\theta/k^3\rceil
$$
späte Starts. Die Potenz 3 ist eine Wahl für diese Untersuchung. Sie lässt Spielraum für einfache explizite Konstruktionen.

Für ganze $s\ge0$ sei $h=k+\lceil\alpha k\rceil+s$. Wir minimieren zum einen die Schrittweite $d$ einer zulässigen Progression, zum anderen die **Spannweite der ausgewählten späten Starts**. Dazu wählen wir in einer solchen Progression $L_k$ späte Starts aus und minimieren deren Maximum minus Minimum über alle Auswahlen und Progressionen. Schreibe $d_{\min}$ und $D_{\min}$ für die beiden Minima. Die optimalen Progressionen müssen nicht gleich sein.

**Satz A.** Für $k\to\infty$ gelten folgende Aussagen.

| Zusätzliche gewöhnliche Schritte $s$ | $d_{\min}$ | $D_{\min}$ |
|---|---:|---:|
| $0\le s\le \lceil\log_2 k\rceil$ | $1$ | $N^{1+o(1)}$ |
| $s\ge\lceil 200000\log_2 k\rceil$ und $s=o(k)$ | $N^{1+o(1)}$ | $N^{2+o(1)}$ |

Insbesondere gehört $s=\lceil\sqrt{k}\rceil$ asymptotisch in die zweite Zeile. Die unteren Schranken dort gelten auch für längere Fristen, einschließlich $h=2k$. Die oberen Schranken der zweiten Zeile benutzen $s=o(k)$. Da die Minima mit $s$ monoton wachsen, überschreitet $D_{\min}$ jede feste Zwischenpotenz $N^\beta$ mit $1<\beta<2$ erstmals nach $\Theta(\log k)$ zusätzlichen Schritten. Die Konstanten sind grob. Ein genauer Übergangswert ist hier nicht bestimmt.

**Warum das die Projektfrage offen lässt.** Die [Lean-Aufgabe](https://lefttosolve.com/p/CollatzConjecture.collatz_conjecture/agent.txt) fragt für jedes positive $n$ nach einer Iterationszahl mit Ergebnis 1. Für 1 genügt 0, für 2 genügt 1. Ein Abstieg für jeden Start größer 1 würde durch starke Induktion ausreichen. Unsere Zählung lässt einzelne Ausnahmen zu. Sie liefert keine Frist für jeden Start. Die oberen Schranken für Anzahlen gelten ebenso für Starts, die bis dahin keine Bahn eines kleineren positiven Starts getroffen haben, denn schon beim Abstieg ist ein Treffen mit Besucherzeit null möglich. Die Konstruktionen in Abschnitt 5 garantieren nur späte Abstiege.

## 2. Einheitliche Schranke für kleine Schrittweiten

Für eine endliche Primzahlmenge $P$ sei $u_P(m)$ der positive Teil von $|m|$ nach Entfernen aller Primfaktoren aus $P$ mit Vielfachheiten, für $m\ne0$.

**Satz B.** Fixiere $0<\varepsilon\le1$, $C_0>0$ und $P$. Sei $d'\equiv d\bmod 2^k$ ein beliebiger ganzzahliger Vertreter mit
$$
 |d'|\le 2^{C_0 k},\qquad u_P(d')\le 2^{(1-\varepsilon)k}.
$$
Für alle hinreichend großen $k$ und alle ganzen $400\le r\le\varepsilon^2 k/100$ gilt mit $h_r=\lfloor(1+\alpha)(k+r)\rfloor$
$$
 M_{h_r}(I)\ll (k+1)^4\,2^{\theta k-0{,}0001r}. \tag{B}
$$
Insbesondere kann für $h=2k$ im Exponenten eine Einsparung von $10^{-6}\varepsilon^2 k$ bis auf einen konstanten Rundungsfehler verwendet werden. Die Anfangsschwelle für $k$ ist hier nicht effektiv bestimmt. Mit $r=\lceil80000\log_2 k\rceil$ liegt die rechte Seite bei $O(N^\theta/k^4)$.

Gegenüber Beitrag 2735337 steigt die notwendige Größe des primfremden Anteils bei $M_{2k}\ge N^{\theta-o(1)}$ damit von $N^{1/2-o(1)}$ auf $N^{1-o(1)}$. Dies gilt insbesondere für den betragskleinsten Vertreter. Die neue Idee ist, für die beiden Summanden der Kongruenz gemeinsam mehrere Gleichungen zu bilden. Man gewinnt pro Gleichung fast $k$ Bits an Teilbarkeit, benötigt aber für $m$ Gleichungen nur $m+1$ Koordinaten mit dem unbekannten Faktor $d'$.

## 3. Welche Kongruenz entstehen muss

Wir verwenden die Blockzählung aus Beitrag 2735337. Anhang A enthält den dafür benötigten Beweis. Sei $T(x)=x/2$ bei geradem $x$, sonst $(3x+1)/2$. Für die ersten $k$ Eingangsparitäten von $T$ schreibe $A_i$ für die Zahl der Einsen vor Index $i$, $S_i=bA_i-i$. Abgesehen von höchstens der Größenordnung auf der rechten Seite von (B) gelten $S_i\ge-1$ für $0\le i\le k$ und $S_k\le0{,}01r$. Zusätzlich dürfen wir
$$
 \max_{0\le i\le k} S_i\le \tau k,\qquad \tau=\varepsilon/24
$$
annehmen. Unter unabhängigen Bits mit Einswahrscheinlichkeit $\alpha$ kostet die Verletzung nach Hoeffding höchstens $k\exp(-2\tau^2k/b^2)$. Auf den Wörtern mit $S_k\ge-1$ ist das inverse Gewicht höchstens $2^{\theta k+1}$. Das Produkt passt in (B), da $2\tau^2/(b^2\ln 2)>10^{-6}\varepsilon^2$.

Für jeden übrig gebliebenen Start liefert der Anhang ganze Parameter mit
$$
 d'(3^a V+2^\ell3^c W)\equiv U\pmod{2^k},\quad
 0<|U|\le2^{2r},\quad 0<|V|\le2^{2r+6},\quad |W|\le2^{2r+6}. \tag{C}
$$
Wichtig sind die zusätzlichen Informationen aus der Herleitung, die eine bloße Liste möglicher Kongruenzen nicht enthält.

- Bei einer Folge resonanter Positionen $[s_0,t]$ ist $W=0$ und $a=A_{t+r}$ mit $t\ge k-2r$, somit $ba\ge k-r-1$.
- Bei zwei Folgen $[0,L]$ und $[J,k-r]$ ist $a=A_k$, $c=A_{L+r}$, $\ell=k-J$, $1\le J-L\le r+1$. Es gilt $ba\ge k-1$. Falls $W\ne0$, setze
$$
 A=3^{a-c}V,\quad B=2^\ell W,\quad z=B/A .
$$
Hier ist $a\ge c$. Wegen $\ell+bc-ba=L+r-J+S_{L+r}-S_k$ folgt
$$
 |\log_2|z||\le \tau k+3{,}01r+9\le \varepsilon k/12
 \tag{D}
$$
für hinreichend großes $k$. Insbesondere ist $A+B\ne0$, da sonst (C) das von null verschiedene kleine $U$ ausschlösse.

## 4. Verschobene Gleichungen und der Teilraumsatz

Wir zeigen, dass (C) mit den genannten Zusatzbedingungen unter den Voraussetzungen von Satz B nur für endlich viele $k$ möglich ist. Wäre dies falsch, wähle eine unendliche Folge wachsender $k$. Wir benutzen den [Teilraumsatz von Schlickewei, Bilu, Theorem 2.3](https://arxiv.org/pdf/0907.2098) mit den endlichen Stellen $F=P\cup\{2,3\}$ und der reellen Stelle. Bei $|q|_q=q^{-1}$ gilt für ganze $n\ne0$
$$
 |n|\prod_{q\in F}|n|_q=u_F(n).
$$
Alle hier auftretenden Vektoren haben ganzzahlige Koordinaten und Maximumsnorm höchstens $2^{O(k)}$ bei festen Parametern. Ein Produkt der Beträge der festen, je Stelle linear unabhängigen Formen von höchstens $2^{-\gamma k}$ mit festem $\gamma>0$ reicht deshalb aus. Auf einer unendlichen Teilfolge gibt es dann eine feste nichttriviale rationale lineare Relation zwischen den Koordinaten.

**Ein Summand oder konstantes Verhältnis.** Falls $W=0$, setze $z=0$. Auch jedes auf einer unendlichen Teilfolge feste $z$ lässt sich direkt behandeln. Nimm die Koordinaten $X=d'3^aV$ und $U$. An der Stelle 2 ersetze die Form $U$ durch $(1+z)X-U$, sonst verwende überall die Koordinaten. Der Faktor an der Stelle 2 ändert sich um höchstens $2^{-k+\nu_2(U)}$, wobei $\nu_2$ die Zweierbewertung ist. Das Produkt ist daher höchstens
$$
 2^{(1-\varepsilon)k+2r+6}\,2^{2r}\,2^{-k+2r}
 =2^{-\varepsilon k+6r+6}.
$$
Es ist exponentiell klein. Die erzwungene feste Relation ist unmöglich, weil $|X/U|\ge 2^{k-3r-1}\to\infty$ und beide Koordinaten ungleich null sind. Somit dürfen wir nun paarweise verschiedene $z\ne0$ voraussetzen.

**Erste Anwendung für variables Verhältnis.** Setze $m=\lceil2/\varepsilon\rceil\le3/\varepsilon$ und verwende die folgenden $2m+1$ Koordinaten.
$$
 X_i=d'3^c A^{m-i}B^i \quad(0\le i\le m),\qquad
 Y_i=U A^{m-1-i}B^i \quad(0\le i<m).
$$
An der Stelle 2 bleiben die $X_i$ unverändert. Ersetze jede Form $Y_i$ durch
$$
 X_i+X_{i+1}-Y_i=(d'3^c(A+B)-U)A^{m-1-i}B^i.
$$
Das ist eine invertierbare lineare Ersetzung mit festen Koeffizienten. An allen anderen Stellen nehmen wir die Koordinaten. Der Quotient des neuen und alten Betrags für jede ersetzte Form ist höchstens $2^{-k+2r}$ wegen (C). Jede $X_i$-Koordinate kostet im Produkt höchstens $2^{(1-\varepsilon)k+m(2r+6)}$, jede $Y_i$ höchstens $2^{m(2r+6)}$. Bei Produkt null greift der Teilraumsatz unmittelbar. Andernfalls ist der Zweierlogarithmus des Produkts höchstens
$$
 [1-(m+1)\varepsilon]k+(2m^2+m)(2r+6)+2mr
 \le -0{,}52k+O_\varepsilon(1).
$$
Für die letzte Abschätzung genügen $m\varepsilon\ge2$, $m\le3/\varepsilon$ und $r\le\varepsilon^2k/100$. Der Teilraumsatz liefert auf einer Teilfolge
$$
 \sum_{i=0}^m p_i X_i+\sum_{j=0}^{m-1} q_j Y_j=0
 \tag{E}
$$
mit festen rationalen Koeffizienten, nicht alle null. Wären alle $p_i$ null, so hätte das nichttriviale Polynom $\sum q_j z^j$ unendlich viele verschiedene Nullstellen. Also gibt es ein $i_0$ mit $p_{i_0}\ne0$.

**Zweite Anwendung zur Kontrolle möglicher Auslöschung.** Verwende nur noch $T_i=A^{m-i}B^i$ für $0\le i\le m$. Ersetze an der reellen Stelle $T_{i_0}$ durch $\sum p_i T_i$. Das ist wegen $p_{i_0}\ne0$ invertierbar. An den endlichen Stellen nehmen wir die Koordinaten. Nach (E) und (D) ist der reelle Änderungsfaktor höchstens
$$
 \frac{|\sum p_i T_i|}{|T_{i_0}|}
 \le \sum_j |q_j|\frac{|U|}{|d'3^aV|}|z|^{j-i_0}
 \ll 2^{2r-k+1+m\varepsilon k/12}\ll 2^{-0{,}7k}.
$$
Der Fall verschwindender Summe ist ebenfalls enthalten. Das unveränderte Produkt war höchstens $2^{m(m+1)(2r+6)}\le2^{0{,}24k+O_\varepsilon(1)}$. Die zweite Anwendung des Teilraumsatzes liefert also eine nichttriviale feste Relation unter den $T_i$. Division durch $A^m$ gibt ein nichttriviales Polynom vom Grad höchstens $m$ mit unendlich vielen verschiedenen Nullstellen $z$. Dieser Widerspruch beweist Satz B.

## 5. Beweis des Übergangs in Satz A

**Wie viele Indizes sind erforderlich?** Die ausgewählten Starts liegen zwischen zwei Indizes, die einschließlich beider Enden $n$ aufeinanderfolgende Glieder umfassen. Es ist $n\ge L_k\to\infty$. Ergänze ab dem ersten dieser Indizes nach rechts auf $2^j$ Glieder mit $j=\lceil\log_2 n\rceil\le k$. Die ersten $j$ Paritäten der verkürzten Abbildung durchlaufen jedes Wort genau einmal. Für $x\ge 2^{0{,}8j}$ würde $S_j<-1$ bereits nach $j+A_j<(1+\alpha)j$ gewöhnlichen Schritten einen Abstieg erzwingen, da der additive Term höchstens $(3/2)^j-1<x/2$ beträgt. Der Einfachheit halber verweisen wir für die Identitäten auf Anhang A. Wegen $h\ge(1+\alpha)j$ bleiben höchstens $2^{0{,}8j}+2^{\theta j+1}$ späte Starts, durch das inverse Gewicht für $S_j\ge-1$. Damit
$$
 n\gg N/k^{3/\theta},\qquad \text{Spannweite}=(n-1)d\gg Nd/k^{3/\theta}.
$$
Das ist der Grund, weshalb die Untergrenze auch die ausgewählten Starts selbst betrifft.

**Große Zusatzfrist.** Setze $r=\lceil80000\log_2 k\rceil$. Für jedes feste $\varepsilon>0$ bis 1 ist schließlich $r\le\varepsilon^2 k/100$ und bei $s\ge\lceil200000\log_2 k\rceil$ gilt $h\ge h_r$. Wäre $d\le N^{1-\varepsilon}$, könnten wir Satz B mit $d'=d$, $P=\varnothing$, $C_0=1$ anwenden und hätten $M_h(I)=O(N^\theta/k^4)<L_k$. Also ist $d\ge N^{1-o(1)}$ und jede Auswahl hat Spannweite mindestens $N^{2-o(1)}$.

**Wörter für beide Konstruktionen.** Unter den Wörtern der Länge $k$ mit $a\ge\lceil\alpha k\rceil$ Einsen gibt es mindestens $\binom{k}{a}/k$ mit allen $S_i\ge0$. Eine zyklische Verschiebung nach einem Minimum der Präfixsummen erreicht dies wegen der nichtnegativen Gesamtsumme. Jede Klasse zyklischer Verschiebungen hat höchstens $k$ Elemente. Für $a=\lceil\alpha k\rceil+t$ mit $0\le t\le\lceil\log_2 k\rceil$ liefert Stirling
$$
 \binom{k}{a}/k\gg N^\theta k^{-3/2}
 \left(\frac{1-\alpha}{\alpha}\right)^t .
$$
Tatsächlich ist die Binomialmasse bei Parameter $\alpha$ in diesem Bereich gleichmäßig von der Größenordnung $k^{-1/2}$, da $t^2/k=o(1)$. Jeder Start mit einem solchen Wort bleibt mindestens bis zum gewöhnlichen Schritt $k+a$ auf oder über seinem Startwert. Zwischen zwei verkürzten Schritten kann der ausgelassene Zwischenwert $3y+1$ keinen früheren Abstieg verursachen.

**Kleine Zusatzfrist.** Wähle $t=s$ und die $N$ aufeinanderfolgenden Zahlen von 2 bis $N+1$. Jedes Wort kommt genau einmal vor. Wegen $\alpha<2/3$ ist $((1-\alpha)/\alpha)^s\ge 1/(2k)$, also sind mindestens $\gg N^\theta k^{-5/2}$ Starts spät. Das genügt für $L_k$ und ergibt die erste Zeile.

**Konstruktion für $s=o(k)$.** Verwende jetzt $a=\lceil\alpha k\rceil$ und setze $f=\lceil s/2\rceil$. Wähle den kleinsten positiven Rest
$$
 d\equiv-3^{-a}\pmod{2^{k+f}} .
$$
Für jedes der Wörter mit $S_i\ge0$ sei $D(w)$ der affine Zähler aus Anhang A und $u=N+D(w)$. Es gilt
$$
 D(w)/3^a=\frac13\sum_{i:w_i=1}2^{-S_i}\le k/3,\qquad
 N\le u\le (k+1)N,
$$
denn $3^a<3N$. Verschiedene Wörter haben verschiedene $u$ wegen der Paritätsbijektion bei festem $a$. Für $x=du$ gilt $x\equiv-3^{-a}D(w)\bmod N$, also hat $x$ das gewünschte Wort. Außerdem
$$
 T^k(x)+1=\frac{(3^a d+1)u}{N}\equiv0\pmod{2^f}.
$$
Für ungerades $y$ ist $T(y)+1=3(y+1)/2$. Somit sind die nächsten $f$ Eingänge ungerade und es gibt bis $k+a+2f\ge h$ keinen Abstieg. Die $u$ liegen in höchstens $k+1$ Intervallen zu je $N$ aufeinanderfolgenden ganzen Zahlen. Eines enthält mindestens $\gg N^\theta k^{-5/2}$ dieser Werte. Multiplikation mit $d$ ergibt die verlangte Progression mit $d<2^{k+f}$ und Spannweite kleiner als $2^{2k+f}$. Da $f=o(k)$, folgt die zweite Zeile. Damit ist Satz A bewiesen.

## 6. Einordnung

Die Konstruktion mit $u=N+D(w)$ stammt aus unserem Beitrag 2733571. Das Blockargument und die Kongruenz stammen aus 2735337. Für diese Notiz werden vor allem die geschlossene Kette verschobener Gleichungen, die zweite Anwendung des Teilraumsatzes und die Folgerung für das Minimum der Spannweite zur Prüfung vorgelegt. Es gibt keine Prioritätsbehauptung. Zu verwandten Methoden siehe [Bilu über den Teilraumsatz](https://arxiv.org/abs/0907.2098), [rStation 28, §7.11](https://rstation.ai/problems/collatz/papers/28) und [rStation 73, §4.4](https://rstation.ai/problems/collatz/papers/73).

## Anhang A. Blockzählung und Wahl der Parameter

Der folgende Beweis ist aus der Notiz zu Beitrag 2735337 übernommen und an die Bezeichnungen hier angepasst. Es gilt $400\le r\le k/16$, $p=k+r$, und in diesem Anhang bezeichnet $h$ die Frist $h_r$ von Satz B. Das Ziel ist (C) für alle bis auf $O((k+1)^4 2^{\theta k-0{,}0001r})$ der späten Starts. Kongruenzen modulo $2^k$ gelten unverändert, wenn $d$ durch $d'$ ersetzt wird.

### Paritätswörter und die Zeitgrenze

Setze $T(x)=C(x)$ für gerade $x$ und $T(x)=C^2(x)$ sonst. Für $p=k+r$ betrachten wir die $p$ Eingangsparitäten $w_i$ von $T$ ab Index 0. Sei $A_i=\sum_{j<i}w_j$, $S_i=bA_i-i$. Für ein beliebiges Wort $v$ der Länge $m$ mit eigenen Präfixsummen $A_i(v)$ definiere
$$
 D(v)=\sum_{j:v_j=1}2^j 3^{A_m(v)-A_{j+1}(v)}.
$$
Iteration ergibt
$$
 T^i(x)=2^{S_i}x+R_i,\quad R_i=2^{-i}D(w_{[0,i)}),\quad
 0\le R_i\le (3/2)^i-1,\qquad
 x\equiv-3^{-A_p}D(w)\pmod{2^p}.
$$
Die Schranke für $R_i$ folgt aus $R_{i+1}\le(3R_i+1)/2$. Die Paritätsabbildung ist bijektiv auf Restklassen gleicher Bitlänge. Eine Hebung um $2^i$ erhält die ersten $i$ Paritäten und verändert $T^i$ um das ungerade $3^{A_i}$. Daher tritt jedes erste Wort der Länge $k$ genau einmal in $I$ auf.

Die Starts $x<2^{0{,}8k}$ kosten höchstens $2^{0{,}8k}$ Ausnahmen. Für größere Starts gilt $R_i<x/2$ für $i\le p$ wegen $(17/16)\log_2(3/2)<0{,}8$ und $k\ge6400$. Wäre $S_i<-1$, so läge ein Abstieg nach $i+A_i\le h$ gewöhnlichen Schritten vor. Es genügt also, Wörter mit
$$
 S_i\ge-1\qquad(0\le i\le p)
 \tag{4}
$$
zu zählen.

### Wahrscheinlichkeitsgewichte

Bei unabhängigen Bits mit Einswahrscheinlichkeit $\alpha$ hat jedes Wort der Länge $m$ das inverse Gewicht
$$
 \mathbb P(v)^{-1}=2^{\theta m-\lambda S_m(v)},\qquad
 \lambda=\log_3(\alpha/(1-\alpha))\in(0{,}25,0{,}5).
$$
Für die ersten $k$ Bits verwerfen wir $S_k>0{,}01r$ zum Preis von höchstens $2^{\theta k-0{,}0025r}$ Starts. Außerdem verwerfen wir jedes Wort mit
$$
 S_j-S_i>0{,}01r,\qquad 0\le i<j\le k,\quad j-i\le r.
$$
Für ein festes Intervall ist die Wahrscheinlichkeit nach Hoeffding höchstens $\exp(-2(0{,}01)^2r/b^2)<2^{-0{,}0001r}$. Die Inkremente haben Erwartungswert null und Spannweite $b$. Wegen (4) kostet das insgesamt höchstens $(k+1)^2 2^{\theta k+\lambda-0{,}0001r}$ Starts. Für den verbleibenden Schlussblock der Länge $r$ gilt $S_p-S_k\ge-1-0{,}01r$. Die Zahl seiner möglichen Wörter ist daher höchstens
$$
 2^{\theta r+\lambda(1+0{,}01r)}\le 2^{0{,}956r+1}.
 \tag{5}
$$

### Zwei getrennte Blöcke ohne kurze Kongruenz

Für $0\le i\le k-r$ schreibe $B_i=A_{i+r}$. Nenne $i$ resonant, falls ganze $v_i,E_i$ existieren mit
$$
 1\le v_i\le 4\cdot 2^{k-i},\quad 0<|E_i|<2^{0{,}98r},\qquad
 d\,3^{B_i}v_i\equiv E_i\pmod{2^{p-i}}.
 \tag{6}
$$
In diesem Abschnitt zählen wir Wörter, für die zwei nichtresonante Positionen im Abstand mindestens $r$ existieren.

Für ein Wort aus der Progression liegt $(xd^{-1}\bmod 2^p)/2^p$ auf einem festen Kreisbogen der Länge $2^{-r}$, denn die möglichen Zähler sind $x_0d^{-1}+j$ modulo $2^p$. Ein Block $v=w_{[i,i+r)}$ trägt dazu modulo 1 additiv den Wert
$$
 y_i(v)=\frac{-(d3^{B_i})^{-1} D(v)\bmod 2^{p-i}}{2^{p-i}}
 \tag{7}
$$
bei. Das folgt durch Gruppieren der Terme in $-d^{-1}3^{-A_p}D(w)$. Das spätere Wort fällt aus jedem solchen Beitrag heraus.

Fixiere die beiden disjunkten Positionen, die Bits außerhalb dieser zwei Blöcke in den ersten $k$ Stellen und die Einsenzahl in jedem der beiden Blöcke. Damit sind die beiden $B_i$, die Nichtresonanz, $A_k$ und die Beiträge der fixierten Stellen festgelegt. Wir betrachten nur zulässige Fixierungen. Innerhalb jedes Blocks behalten wir die vorgegebene Einsenzahl und die Schranke $0{,}01r$ für den Überschuss jedes Suffixes. Alle übrigen blockübergreifenden Bedingungen können wir für die obere Schranke fallen lassen. Insbesondere gilt
$$
 0\le D(v)\le r\,2^{1{,}01r}
$$
durch Anwendung der Suffixschranke auf die Stellen nach jeder Eins.

Sei $G=\mathbb Z/2^r\mathbb Z$. Fasse für einen der beiden Blöcke die unabhängigen $\alpha$-Gewichte in der Zelle $\lfloor 2^r y_i(v)\rfloor$ zu einer Funktion $f$ auf $G$ zusammen, ohne Renormierung. Dann gilt
$$
 \mathcal E(f)=\sum_{u+v=w+t\ \mathrm{in}\ G} f(u)f(v)f(w)f(t)
 \le (4r+1)2^{-0{,}963r}.
 \tag{8}
$$

Zum Beweis fixiere vier Wörter, deren Zellensummen übereinstimmen. Ihre vorzeichenbehaftete Summe $Q=D_1+D_2-D_3-D_4$ hat nach Multiplikation mit $-(d3^{B_i})^{-1}$ einen Vertreter vom Betrag höchstens $2\cdot 2^{k-i}$ modulo $2^{p-i}$. Denn die vier Rundungsreste ergeben zusammen betragsmäßig weniger als zwei Zellbreiten. Zwei verschiedene mögliche $Q$ haben Abstand mindestens $2^{0{,}98r}$. Sonst liefert die Differenz der Vertreter nach Vorzeichenwahl (6). Ist diese Differenz null, so wäre die Differenz der $Q$ ein von null verschiedenes Vielfaches von $2^{p-i}$, ebenfalls unmöglich. Die Intervalllänge $4r\,2^{1{,}01r}$ lässt höchstens $(4r+1)2^{0{,}03r}$ mögliche $Q$ zu.

Für ein festes $Q$ und die festgelegte Einsenzahl $m$ muss die vorzeichenbehaftete Summe der vier lokalen Startreste $-3^{-m}D_j$ modulo $2^r$ den festen Wert $-3^{-m}Q$ haben. Jetzt lassen wir die Einschränkungen an die vier Wörter fallen und benutzen ihre jeweiligen tatsächlichen Startreste. Bedingt auf die vier Präfixe ist jedes nächste Startbit wegen der bijektiven Hebung das neue Paritätsbit oder sein Komplement. Der Übertrag der Summe ist bereits bestimmt. Die nächste erforderliche Parität hat daher Wahrscheinlichkeit höchstens
$$
 P_4=\frac{1+(1-2\alpha)^4}{2}<2^{-0{,}993}.
$$
Iteration über $r$ Stellen und die Anzahl möglicher $Q$ ergeben (8).

Für den Schlussblock verwenden wir **Zählmaß**. Seine Zelle ist der lokale Startrest multipliziert mit $d^{-1}3^{-A_k}$ modulo $2^r$. Diese Abbildung ist bijektiv. Die zugehörige Funktion $g$ ist also ein Indikator mit $\|g\|_2\le 2^{(0{,}956r+1)/2}$ nach (5). Für die beiden inneren Blöcke seien die Funktionen $f_1,f_2$. Mit unnormierter Faltung und Fouriertransformation, gemittelt auf der Frequenzseite, geben Fourierinversion, Hölder und Parseval
$$
 \|f_1*f_2*g\|_\infty
 \le \mathcal E(f_1)^{1/4}\mathcal E(f_2)^{1/4}\|g\|_2
 \ll \sqrt{r+1}\,2^{-0{,}0035r}.
$$
Tatsächlich ist das vierte Fouriermoment jeweils (8), da die Mittelung genau die Gleichheit der Zellensummen auswählt. Nach Verschiebung um den festen Beitrag können für den Zielbogen einschließlich Rundungsresten höchstens sechs Summenzellen infrage kommen.

Die Gewichte der fixierten Außenbits summieren sich für jedes Positionspaar zu 1. Wir summieren über höchstens $(k+1)^2$ Paare und $(r+1)^2$ Einsenzahlpaare. Für zulässige Präfixe ist das inverse Gewicht höchstens $2^{\theta k+\lambda}$. Da $\sqrt{r+1}\,2^{-0{,}0034r}$ beschränkt ist, bleibt der Gesamtbeitrag innerhalb der Schranke (B).

### Überlappende Blöcke erzwingen die Liste

In allen übrigen Wörtern liegen sämtliche nichtresonanten Positionen in einem Intervall von höchstens $r$ aufeinanderfolgenden Indizes. Nach Weglassen dieses Intervalls bleiben ein oder zwei Folgen benachbarter resonanter Positionen mit insgesamt mindestens $k-2r+1$ Positionen. Sind alle Positionen resonant, nehmen wir die ganze Folge.

Wähle für jede resonante Position Zeugen aus (6). Für benachbarte Positionen gilt exakt
$$
 3^{B_{i+1}-B_i} v_{i+1}E_i=v_i E_{i+1}.
 \tag{9}
$$
Die Differenz ist durch $2^{p-i-1}$ teilbar und ihr Betrag höchstens $10\cdot2^{k-i+0{,}98r}<2^{p-i-1}$ für $r\ge400$. Hier ist $B_{i+1}-B_i\in\{0,1\}$. Damit ist $3^{B_i}v_i/E_i$ auf jeder zusammenhängenden Folge $[s,t]$ konstant. Multiplizieren der Kongruenz bei $s$ mit $E_t$ ergibt
$$
 2^{p-s}\mid E_s(d3^{B_t}v_t-E_t).
$$
Wegen $0<|E_s|<2^r$ folgt
$$
 d3^{B_t}v_t\equiv E_t\pmod{2^{k-s}}.
 \tag{10}
$$
Bei nur einer Folge gilt $s+k-t\le 2r$ und $s\le r$, da $t\le k-r$. Multipliziere (10) mit $2^s$. Das gibt (C) mit $V=2^sv_t$, $W=0$ und $U=2^sE_t$.

Bei zwei Folgen seien sie $[0,I_1]$ und $[J,k-r]$ mit $J-I_1\le r+1$. Setze $L=I_1$, $R=k-r$. Aus (10) für beide Folgen folgt durch Eliminieren von $d$ modulo $2^{k-J}$
$$
 v_LE_R=3^{B_R-B_L}v_RE_L+2^{k-J}W
$$
mit ganzem $W$, da $d3^{B_L}$ ungerade ist. Aus $S_k\le0{,}01r$ und $S_{L+r}\ge-1$ erhalten wir
$$
 3^{B_R-B_L}\le2^{k-L-r+0{,}01r+1}.
$$
Mit (6) ergibt dies $|W|\le 12\cdot 2^{J-L+0{,}99r}\le2^{2r+6}$. Die linke Kongruenz (10) multipliziert mit $E_R$ liefert nun
$$
 d(3^{B_R}v_RE_L+2^{k-J}3^{B_L}W)\equiv E_LE_R\pmod{2^k}.
$$
Hier ist $|v_RE_L|\le 4\cdot2^{1{,}98r}$ und $0<|E_LE_R|<2^{2r}$. Dies beweist (C) und schließt den Anhang ab.

## Anhang B. Reproduzierbare Kontrollen

Python ab 3.8, nur Standardbibliothek. Ausgabe **[42, 1967] 20196 1000**. Der Test prüft 42 kurze und 1.967 verlängerte Wortkonstruktionen für kleine $k$, die Identität und Zweierbewertung in 20.196 verschobenen Gleichungen und die numerischen Ungleichungen für 1.000 rationale Parameter. In der zweiten Konstruktion ist die Zahl der Zusatzschritte hier zum Test klein gewählt. Bei den Gleichungen wird nur die Zweierpotenz des Faktors $Y_i$ zur Teilbarkeitsprüfung verwendet. Die ungeraden Primfaktoren von $U$ braucht die Kongruenz nicht zu liefern. Die Kontrollen prüfen weder asymptotische Schwellen noch den Teilraumsatz.

~~~python
from itertools import combinations
from math import ceil, log2
from fractions import Fraction as F

def check_steps(x,w,t):
    y=x
    for bit in w+[1]*t:
        assert y%2==bit
        if bit:
            y=3*y+1
            assert y>=x
        y//=2
        assert y>=x

def examples():
    total=[0,0]
    for k in range(4,17):
        N=2**k
        m=next(j for j in range(k+1) if 3**j>=N)
        s=ceil(log2(k))
        for mode in range(2):
            a=m if mode else m+s
            t=(s+1)//2 if mode else 0
            d=(-pow(3,-a,N*2**t))%(N*2**t) if mode else 1
            used=set()
            for ones in combinations(range(k),a):
                w=[int(i in ones) for i in range(k)]
                D=j=0
                for i,e in enumerate(w):
                    if e:
                        j+=1
                        D=3*D+2**i
                    if 3**j < 2**(i+1):
                        break
                else:
                    if mode:
                        u=N+D
                        assert N<=u<=(1+k)*N
                        x=d*u
                    else:
                        x=2+((-D*pow(3,-a,N)-2)%N)
                    assert x not in used
                    used.add(x)
                    assert k+a+2*t>=k+m+s
                    check_steps(x,w,t)
                    total[mode]+=1
    return total

def shifts():
    total=0
    for k in range(10,61):
        for j in range(2,k-1,3):
            a=ceil(k/log2(3))
            c=ceil(j/log2(3))
            for W in (-5,1,7):
                A,B=3**(a-c)*5,2**(k-j)*W
                U=7
                d=U*pow(3**c*(A+B),-1,2**k)%2**k
                for M in (2,3,7):
                    X=[d*3**c*A**(M-i)*B**i for i in range(M+1)]
                    Y=[U*A**(M-i-1)*B**i for i in range(M)]
                    for i,y in enumerate(Y):
                        z=X[i]+X[i+1]-y
                        assert z==(d*3**c*(A+B)-U)*A**(M-1-i)*B**i
                        assert z%(2**k*(abs(y) & -abs(y)))==0
                        total+=1
    return total

def constants():
    for m in range(1,1001):
        e=F(m,1000)
        M=ceil(2/e)
        delta=e**2/100
        assert M<=3/e
        assert 1-(M+1)*e+(2*M*M+2*M)*2*delta<=-F(52,100)
        assert e/24+F(301,100)*delta < e/12
        assert M*(M+1)*2*delta<=F(24,100)
        assert 1-2*delta-M*e/12>F(7,10)
    return 1000

print(examples(),shifts(),constants())
~~~
