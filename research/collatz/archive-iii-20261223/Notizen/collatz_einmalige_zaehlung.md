# Einmalige Zählung langer Besucher bei Collatz-Treffen

Forschungsnotiz vom 16. Dezember 2026 · Herleitung auf Papier, ohne Lean-Verifikation und ohne unabhängige Begutachtung

## 1. Was sich verbessert

Der gewöhnliche Schritt $C$ halbiert gerade Eingänge und bildet ungerade auf $3x+1$ ab. Der verkürzte Schritt $T$ schließt im zweiten Fall die anschließende Halbierung ein. Alle Treff- und Abstiegszeiten in der Aussage zählen gewöhnliche Schritte.

Für $x>1$ betrachte Treffen $C^i(x)=C^j(z)$ mit $1\le z<x$ und $i,j\ge0$. Es seien $H_0$ das Minimum von $i$ bei beliebig langer Besucherzeit, $H$ das Minimum von $\max(i,j)$, $B$ die kleinste mögliche Maximalhöhe auf beiden Wegen einschließlich ihrer Endpunkte und $D$ die erste Zeit unter $x$. Leere Minima sind unendlich. Es gilt $H_0\le H\le D$. Setze $G=D-H_0$ bei endlichem $D$ und $G=\infty$ sonst.

Wir schreiben
$$
 k=\lfloor\log_2 X\rfloor,\quad L=\log_2 V,\quad b=\log_2 3,\quad
 \alpha=1/b,\quad \theta=H_2(\alpha),\quad
 \delta=1-\theta=0{,}05004447\ldots ,
$$
wobei $H_2$ die binäre Entropie ist. Sei
$$
 \mathcal S_V=\{X\le x<2X:\ B(x)>Vx\}.
$$

**Ergebnis A, ohne die externe Entropieabschätzung.** Unter Verwendung der Abschnitte 2 bis 6 von Projektbeitrag 2723009 gibt es absolute Konstanten $c,C>0$, sodass für alle genügend großen ganzen $X$, $1\le V\le X^{0{,}051}$ und alle $t\ge0$ gilt
$$
 \#\{x\in\mathcal S_V:G(x)>t\}
 \le C\left(\frac XV e^{-ct}+\frac{X^\theta}{k^{3/2}}\right). \tag{1}
$$
Die frühere Abschätzung hatte im zweiten Term einen zusätzlichen Faktor $1+\min(t,L)$ und im Exponenten nur $\min(t,L)$. Bei der früheren oberen Grenze $V=k X^\delta$ beträgt die zweite Schranke relativ zu $X/V$ jetzt $O(k^{-1/2})$, unabhängig von der Frist. Die erste Schranke in (1) ist weiterhin eine obere Schätzung der Anzahl, auch wenn der zweite Term für noch größere $V$ dominiert.

**Ergebnis B, mit einer zusätzlichen Literaturvoraussetzung.** Angenommen, die Abschätzung (R17) in [Lyapunov Weaver, A power improvement for uniform Collatz interval compression, v3, Abschnitt 8.3](https://rstation.ai/problems/collatz/papers/28) gilt im dort bezeichneten Parameterbereich. Dann existiert ein festes $\eta>0$ mit $\delta+\eta<0{,}051$, sodass für alle $1\le V\le X^{\delta+\eta}$ und $t\ge0$
$$
 |\mathcal S_V|\asymp X/V,\qquad
 \#\{x\in\mathcal S_V:G(x)>t\}
 \ll (X/V)e^{-ct}+X^{\theta-2\eta}. \tag{2}
$$
Außerdem lässt sich eine einzige Menge $E_X\subset[X,2X)$ mit $|E_X|\ll X^{\theta-2\eta}$ festlegen, unabhängig von $V,t$. Für ein festes $\lambda>0$ gilt dann
$$
 \frac1{|\mathcal S_V|}\sum_{x\in\mathcal S_V\setminus E_X}
       e^{\lambda G(x)}\ll1. \tag{3}
$$
Wird der Abstand bei $k$ abgeschnitten, gilt dieselbe Schranke mit $\min(G,k)$ auf der **gesamten** Menge $\mathcal S_V$, eventuell mit kleinerem $\lambda$. Alle oberen Schranken gelten wegen $H_0\le H\le D$ auch für den entsprechend definierten Abstand $D-H$.

Die externe Voraussetzung wird hier nicht vollständig nachgeprüft. Insbesondere gibt es keine ausgewertete numerische Größe für $\eta$. Beide Ergebnisse setzen den eigenen früheren Vergleichsbeweis voraus. Der Text benennt die darin verwendeten Schritte und gibt alle Änderungen an. Ein Anspruch auf Priorität gegenüber der gesamten Literatur wird nicht erhoben.

**Offene Aufgabe.** [Left to Solve](https://lefttosolve.com/p/CollatzConjecture.collatz_conjecture/agent.txt) verlangt für jedes positive natürliche $n$ ein $m\ge0$ mit $C^m(n)=1$. Die [klassische Definition](https://en.wikipedia.org/wiki/Collatz_conjecture) entspricht dieser Aussage, einschließlich $m=0$ bei $n=1$ und $m=1$ bei $n=2$. Auch die bessere Ausnahmezahl in (2) kann mit $X$ wachsen. Ein einzelner Start ohne Abstieg ist durch sie nicht ausgeschlossen.

## 2. Der gemeinsame Übertragungssatz

Für einen ganzzahligen Horizont $p$ mit $k\le p\le1{,}001k$ definiere
$$
 U_X(p)=\#\{X/2\le w\le2X:T^i(w)\ge w\ \ (1\le i\le p)\}.
$$
Wir zeigen für $1\le V\le X^{0{,}051}$ und alle $t\ge0$
$$
 \#\{x\in\mathcal S_V:G(x)>t\}
 \ll (X/V)e^{-ct}+U_X(p). \tag{4}
$$
Der Horizont wird frei gewählt. Der Beitrag der beliebig langen Besucher hat einen absoluten Vorfaktor. Das erlaubt den Austausch der Überlebensschranke.

### 2.1 Notation, eingesetzte Abschätzungen

Für ein Wort aus $j$ Eingangsparitäten von $T$ mit $a_j$ Einsen sei
$$
 S_j=ba_j-j,\quad F_j=2^{S_j},\qquad
 T^j(x)=F_j x+R_j=C^{\tau_j}(x),\quad \tau_j=j+a_j,\qquad
 0\le R_j\le (3/2)^j-1.
$$
Der additive Fehler ist bis $p$ gleichmäßig $o(X)$. Jede Paritätsfolge der Länge $j$ legt eine Klasse modulo $2^j$ fest. Zwei Hebungen im Abstand $2^i$ unterscheiden sich nach $i$ Schritten um eine ungerade Dreierpotenz. Für Ereignisse einer festen Länge $j$ gilt daher als obere Zählung im betrachteten Intervall
$$
 O\big(X\max(1,2^{j-k})\,\mathbb P_0(\text{Ereignis})\big), \tag{5}
$$
wobei $\mathbb P_0$ faire Bits verwendet. Für $\mathbb P_1$ mit unabhängigen Bits der Einswahrscheinlichkeit $3/4$ ist das Gewicht gegenüber $\mathbb P_0$ genau $F_j$.

Die klassische Überlebensschranke aus Abschnitt 2 von 2723009, nach [Paper 178](https://rstation.ai/problems/collatz/papers/178), ist
$$
 U_X(j)\ll X\,2^{-\delta j}(j+1)^{-3/2}\qquad (0\le j\le k). \tag{6}
$$
Hier ist $U_X(j)$ analog für kürzere Zeiten definiert. Kurz zur Herleitung: Überleben erfordert $a_i-\alpha i\ge-1$ wegen des additiven Fehlers. Bei unabhängigen Bits der Einswahrscheinlichkeit $\alpha$ kostet die Barriere bei Endstand $z\ge-1$ höchstens $O((2+z)(j+1)^{-3/2})$. Die erste und die rückwärts negierte letzte Drittelstrecke kosten die beiden einseitigen Schranken $O((j+1)^{-1/2})$ und $O((2+z)(j+1)^{-1/2})$. Dazwischen liegt ein Binomialatom. Die einseitige Schranke für Barriere $-a$ folgt durch Stoppen am Austritt aus $[-a,\sqrt j]$ oder bei $j$. Bei Mittel null ist das zweite Moment der gestoppten Höhe höchstens $(1+a)(1+\sqrt j)$ und zugleich die Schrittvarianz mal die erwartete Stoppzeit. Das beschränkt den oberen Austritt und das Ausbleiben des Austritts. Der Wechsel zu fairen Bits multipliziert mit $2^{-\delta j}((1-\alpha)/\alpha)^z$. Die Summe ist geometrisch beschränkt.

### 2.2 Erstes Überschreiten nach der ursprünglichen Wortlänge

Für große $V$ gilt $L\le0{,}052 k$. Wenn $x\in\mathcal S_V$ bis $p$ unter $x$ fällt, muss vorher oder dabei $S_j>L-2$ gelten. Sonst wäre der Abstieg selbst ein Treffen mit Höhe höchstens $Vx$, weil jeder übersprungene Wert das Doppelte des verkürzten Folgewerts ist. Die übrigen Starts kosten höchstens $U_X(p)$.

Sei $n$ die erste Überschreitung. Es gilt $L-2<S_n\le L-1$. Die präfixfreien Stoppwörter bis $k$ kosten $O(X/V)$ durch Gewichtswechsel. Für $k<j\le p$ verwenden wir (5). Mit $\mu=3b/4-1$ gilt
$$
 \mathbb P_1(S_j\le L)
 \le 2^{-2(\mu-0{,}052)^2 j/(b^2\ln2)}
 \le 2^{-0{,}021j}.
$$
Die Zahl der Starts mit $k<n\le p$ ist deshalb
$$
 \ll(X/V)\sum_{j=k+1}^p 2^{j-k-0{,}021 j}
 \ll(X/V)2^{-0{,}019k}. \tag{7}
$$
Diese Abschätzung trägt die Rundung bei nicht vollständig belegten Wortklassen mit. Damit gilt bereits $|\mathcal S_V|\ll X/V+U_X(p)$.

### 2.3 Was der Vergleichsbeweis liefert

Für große ganze $K\le\lambda_0L$ mit kleiner fester Konstante $\lambda_0$ wählen wir nach $n$ das erste $N$ mit $S_N\le K$ und das Ziel $y_x=T^N(x)$. Die Abschnitte 2 bis 6 von *Mitwachsende Fristen für den Abstand zwischen Collatz-Treffen und Abstieg*, Projektbeitrag 2723009, liefern für die bis $k$ erfassten ersten Überschreitungen außerhalb von $O((X/V)e^{-cK})$ Verlust folgende Bedingungen:
$$
 n\le7L,\quad N\le15L,\quad K-1<S_N\le K,\quad
 T^{N+20K}(x)<X,\qquad N+20K\le k. \tag{8}
$$
Es sind $O(KL)$ Möglichkeiten für $n,N,a_n,a_N$ mit jeweils fairer Masse $O(1/(VL))$. Nach Streichung der Erstpassagebedingungen zum Zweck der oberen Fehlerschätzung sind die beiden Blöcke gleichmäßig bei vorgegebenen Einsenzahlen. Die dortige Rechnung verlangt nur kleine feste Abweichungen der Anteile von $3/4$ und $1/2$, sowie $15L+20K\le k$. Das gilt weiterhin, da $15\cdot0{,}052=0{,}78$ und $\lambda_0$ verkleinert werden darf. Die frühere Benutzung von (6) zur Existenz der ersten Überschreitung wurde bereits durch Abschnitt 2.2 ersetzt.

Die folgenden Details sind entscheidend für die Erweiterung über die Wortlänge $k$. Ein Besucher ist ein Weg aus einem Start $w$ mit $X/2\le w\le 2X$, der $y_x$ nach $j$ verkürzten Schritten erreicht. Sei $g$ seine Zahl ungerader Schritte und $a=a_N$. Für $j\le p$ gilt nun mit etwas größerer fester Bandbreite
$$
 K-4\le bg-j\le K+4. \tag{9}
$$
Denn $R_j=o(X)$ und $x/w$ liegt zwischen $1/2$ und $4$. Für $w<x$ oder $w\in[X,2X)$ genügt bei großem $X$ das engere frühere Band $K-3\le bg-j\le K+3$ in den hier benötigten Fällen, da dann $w$ entweder im Hauptintervall liegt oder der letzte Wert unter $x$ mit $T(w)\ge x$ ist. Im Folgenden betrachten wir nur diese beiden Fälle. Dann ist $x/w$ zwischen $1/2$ und $2$.

Die Barriere (7) des früheren Beitrags schließt Grade $g\le a-J$ aus, $J=\lceil\zeta K\rceil$ mit kleinem festem $\zeta>0$. Bei $g\le a$ folgt $|j-N|=O(J)$. Bei $g>a$ stoppt man rückwärts nach der $a$-ten ungeraden Inversion. Das Präfix hat Länge $N+e$ mit $e\ge-CJ-O(1)$. Die Zahl solcher Präfixe pro Länge ist höchstens $C2^{CJ}(1+2^e)$, weil der ganzzahlige affine Zähler bei festem Ziel modulo $3^a$ bestimmt und seine Größe durch die Barriere begrenzt ist. Hier und im Folgenden sind die zuvor fixierten Parameter in den Konstanten enthalten.

## 3. Der Übergang über die Wortlänge $k$

Für $j\le k$ bleibt der Vergleich aus Beitrag 2723009 in Kraft. Wir zeigen, dass die zusätzlichen Wege $k<j\le p$ mit einem exponentiell kleinen Fehler entfernt werden können. Für diese gilt $j-N\ge k/5$, da $N\le15 L\le0{,}78k$. Insbesondere ist $g>a$ für große $k$ durch (9).

Für einen konkreten Fortsetzungsweg mit $g-a$ weiteren ungeraden Inversionen wird eine Klasse modulo $3^{g-a}$ der freien ternären Stellen benötigt. Bei gleichmäßiger Verteilung dieser Stellen ist nach einem festen legalen Präfix bis Grad $a$ der Zwischenwert wieder ternär gleichverteilt. Denn $y=y_0+3^az$ geht auf einen festen Wert plus $2^{N+e}z$ über. Für alle Fortsetzungen der Länge $t'$ ist damit der Erwartungswert der Summe ihrer Faktoren hoch $3/2$
$$
 \sum_{i=0}^{t'}\binom{t'}i3^{-i}(3^i/2^{t'})^{3/2}
 =\rho^{t'},\qquad \rho=(1+\sqrt3)/2^{3/2}<2^{-0{,}05}.
$$
Das Präfix hat Faktor $2^{S_N-e}$, also muss der Fortsetzungsfaktor mindestens $2^{e-4}$ sein. Mit Markov erhalten wir für $j-N=e+t'\ge k/5$ die obere Schranke der ternären Masse
$$
 C2^{CJ}\sum_{\substack{e\ge-CJ-O(1),\ t'\ge0\\e+t'\ge k/5}}
 (1+2^e)2^{-3e/2}\rho^{t'}
 \ll 2^{C'J}2^{-0{,}005 k}. \tag{10}
$$
Tatsächlich ist entweder $e\ge k/10$ oder $t'\ge k/10$. Im ersten Fall liefert die geometrische Summe sogar $2^{-k/20}$, im zweiten liefert $\rho^{k/10}$ die angegebene Schranke. Negative $e$ kosten höchstens einen Faktor $O(2^{C''J})$.

**Übertragung auf ganze Starts.** Bei festem Originalwort ist $x=x_0+2^N z$, $y_x=y_0+3^a z$. Die für den Besucher nötige Klasse hat im $z$-Intervall höchstens $X/(2^N3^{g-a})+1$ Vertreter. Für Wörter im Band (9) gilt
$$
 2^N3^{g-a}=2^{j+(bg-j)-S_N}\le 32\cdot 2^p.
$$
Der Übergang von der rechnerischen Masse zur ganzzahligen Zählung kostet somit höchstens $1+32\cdot2^{p-k}\le33\cdot2^{0{,}001k}$. Hier wird der Faktor nur auf die im Band liegenden Wörter angewendet, bevor man die positive Summe wie in (10) vergrößert. Die vorherige Rechnung bis $k$ allein würde diesen Faktor nicht rechtfertigen.

Wähle $\lambda_0$ nach Festlegung der Konstanten in (10) so klein, dass $C'J\le0{,}001k$ für große $k$. Damit verbleibt $O(2^{-0{,}003k})$ pro Originalwort, relativ zu $X/2^N$. Die Summation über die Blockfenster kostet $O(KX/V)$ und gibt einen zulässigen Fehler $O((X/V)e^{-cK})$.

## 4. Symmetrischer Vergleich und einmalige Zählung

Es bleibt zu erklären, warum die vorangehende Auswahl **auch andere Starts aus derselben Gruppe** als kurze Besucher ausschließt. Die Gruppe bezieht sich hier stets auf dasselbe $X,V,K$.

Bei $j\le k$ werden in Abschnitt 6.1 des früheren Beweises zunächst alle Vergleiche mit $j-N>C_9J$ durch die Rechnung mit dem Moment $3/2$ entfernt. Die verbleibenden Vergleiche haben $|j-N|+|g-a|=O(J)$. Diese Schritte verwenden an $w$ nur das Faktorband. Nach Ausrichtung am gemeinsamen Ende bleiben $O(2^{C J})$ mögliche ungerade affine Beziehungen zwischen den zwei Zuständen, unabhängig von der Größenordnung der Startwerte relativ zueinander.

In Abschnitt 6.3 derselben Rechnung erzwingen die Paritätsabschätzungen einen Zeitpunkt zwischen $n/16$ und $n/8$, zu dem beide Suffixe denselben Faktor besitzen. Solange die beiden Wege bis dahin **verschiedene Zustände** haben, ist ihr Abstand einerseits mindestens $2^{S_i-K/4}$, andererseits höchstens $C2^{S_i-K/2}$. Die erste Schranke entsteht aus dem Produkt der Abstände an Stellen mit gleicher Steigung, die zweite aus der Korrektur der beiden Rückwärtswege. Die Vorzeichen des Zustandsunterschiedes gehen nicht ein.

Die einzige Verwendung von $w<x$ im letzten Widerspruch lässt sich für zwei verschiedene Starts aus $\mathcal S_V$ ersetzen. Bei einer früheren Gleichheit haben beide höchstens $n/8+C_{10}J$ verkürzte Schritte bis zum Treffen. Die gewöhnlichen Höhen sind durch
$$
 2(\max(x,w)+1)(3/2)^{n/8+C_{10}J}<V\max(x,w)
$$
beschränkt, da $n\le7L$ und $K\le\lambda_0 L$. Dies widerspricht der Definition von $B$ für den größeren der beiden Starts. Ist der Besucher hingegen der letzte kleinere Start vor der Ankunft, gilt das ursprüngliche Argument für $x$. Alle probabilistischen Ausschlüsse betreffen die zulässigen Beziehungen gemeinsam. Eine Multiplikation der Fehlermasse mit der Zahl der anderen Starts ist nicht erforderlich.

Bezeichne die verbleibende Menge mit $\mathcal A$. Für $x\in\mathcal A$ gilt daher

- Kein $w<x$ mit $T(w)\ge x$ erreicht $y_x$ in höchstens $p$ Schritten.
- Kein anderes $x'\in\mathcal A$ erreicht $y_x$ in höchstens $p$ Schritten.

Insbesondere ist $x\mapsto y_x$ injektiv. Erreicht irgendein kleinerer Start $y_x$, wähle den letzten Wert $w<x$ vor dieser Ankunft. Die restliche Länge ist größer als $p$, und alle weiteren Zustände bis $y_x$ sind mindestens $x$. Damit ist $w$ in $U_X(p)$ erfasst.

**Einmaligkeitslemma.** Derselbe Wert $w$ kann nicht zwei verschiedene Starts in $\mathcal A$ kosten.

Wären $y_x,y_{x'}$ auf der deterministischen Bahn ab $w$ nacheinander zugeordnet, sei $d'$ der Zeitabstand, mit $y_x$ zuerst. Gleichzeitige Ankunft widerspricht der Injektivität. Nach (8) liegt spätestens $20K$ Schritte nach $y_x$ ein Wert unter $X\le x'$ vor. Da $w$ für die zweite Zuordnung der letzte Wert unter $x'$ sein muss, folgt $0<d'<20K$. Nun erreicht aber $x$ selbst das Ziel $y_{x'}$ in $N_x+d'\le k\le p$ Schritten. Dies widerspricht dem zweiten Ausschluss, unabhängig davon, welcher der beiden Starts größer ist. Damit ist das Lemma bewiesen.

Nach Entfernung von höchstens $U_X(p)$ weiteren Starts erreicht kein kleinerer Start $y_x$ unter $T$. Ein gewöhnliches Treffen vor $\tau_N$ hätte bei Bedarf nach einer weiteren Halbierung einen gemeinsamen verkürzten Endpunkt spätestens bei $y_x$ geliefert. Jeder übersprungene Wert ist gerade. Somit folgen aus (8)
$$
 \tau_N\le H_0\le H\le D\le\tau_{N+20K}\le \tau_N+40K.
$$
Zusammen mit der anfänglichen Entfernung in Abschnitt 2.2 ergibt das
$$
 \#\{x\in\mathcal S_V:G>40K\}
 \ll (X/V)e^{-cK}+U_X(p). \tag{11}
$$
Insbesondere ist die bisherige Mehrfachzählung pro Besucher beseitigt.

## 5. Alle Fristen und der Übergang zu einer Potenzersparnis

Für $t\le120L$ wähle $K=\lfloor\min(t/40,\lambda_0 L)\rfloor$. Wenn $K$ groß genug ist, gilt $K\gg t$ mit einer möglicherweise kleinen absoluten Konstante. Andernfalls genügt die grobe Zählung für $|\mathcal S_V|$. Für $120L<t\le2p$ impliziert $G>t$ auch $D>t$. Dann überlebt der Start $\lfloor t/3\rfloor\le k$ verkürzte Schritte. Nach (6) kostet dies höchstens
$$
 O(X2^{-\delta t/3})=O((X/V)2^{-(\delta/3-1/120)t}).
$$
Der Exponent ist positiv. Für $t>2p$ genügt $U_X(p)$, da ein verkürzter Abstieg bis $p$ in höchstens $2p$ gewöhnlichen Schritten stattfindet. Für beschränkte $V$ verwendet man bei beschränktem $t$ die triviale Zählung und ansonsten dieselbe Überlebensrechnung. Damit ist (4) bewiesen. Die Wahl $p=k$ und (6) geben (1).

### 5.1 Die externe Voraussetzung

Die weitergehende Aussage benutzt [Paper 28, v3, (R16) und (R17)](https://rstation.ai/problems/collatz/papers/28). Wir geben den benötigten Teil in eigener Notation an. Wähle $\theta<d<1$ und ein hinreichend kleines festes $0<\varepsilon<0{,}001$ mit $\varepsilon/(\alpha(1+\varepsilon))<c_d$ aus der dortigen Entropieabschätzung (R4). Bei $p=k+\lfloor\varepsilon k\rfloor$ ist nach (R17) die Anzahl der $w$ in jedem Intervall aus $2^k$ aufeinanderfolgenden nichtnegativen ganzen Zahlen mit $a_p(w)\ge\alpha p-2$ höchstens
$$
 C k\,2^{\theta k-(d-\theta)\lfloor\varepsilon k\rfloor}. \tag{12}
$$
Dies ist eine Aussage über ursprüngliche Starts. Eine Abschätzung nur für die Zahl verschiedener Endwerte hätte für (4) nicht genügt.

Bei Überleben bis $p$ gilt $T^p(w)\ge w$, also $2^{S_p}\ge1-o(1)$ wegen $w\ge X/2$ und $(3/2)^p=o(X)$. Damit $a_p\ge\alpha p-2$ für große $X$. Eine beschränkte Anzahl von Intervallen deckt $[X/2,2X]$ ab. Wähle nun $0<\eta<\min((d-\theta)\varepsilon/4,\,0{,}051-\delta)$. Nach Absorption des Faktors $k$ folgt
$$
 U_X(p)\ll X^{\theta-2\eta}. \tag{13}
$$
Dies gibt die obere Zählung in (2). Für $V\le X^{\delta+\eta}$ ist (13) höchstens $O(X^{-\eta}X/V)$.

Die Quelle leitet (R17) über eine reelle Konzentrationsabschätzung für kanonische Startreste und eine geometrische Gewichtung her. Der Übergang von (R17) zu (13) benötigt keine Verteilungshypothese über zuvor ausgewählte Überlebende. Der tiefere Entropiebeweis aus der Quelle wird als Eingabe behandelt. Seine Schwellen sind nicht effektiv angegeben.

### 5.2 Ein einziges Ausnahmeset

Nimm $E_X$ als die Menge der $x\in[X,2X)$ ohne verkürzten Abstieg durch $p$. Diese Menge hängt allein von $X$ und dem fest gewählten $\varepsilon$ ab. Außerhalb von $E_X$ gilt $G\le2p$. Auf $0\le t\le2p$ lässt sich der Zusatzterm aus (13) durch $O((X/V)e^{-c't})$ absorbieren. Dafür genügt $0<c'\le c$ mit $2{,}002c'<\eta\ln2$. Für größere $t$ ist die Restmenge leer. Integriert man mit dem Gewicht $\lambda e^{\lambda t}$ für $0<\lambda<c'$, erhält man nach Division durch die in Abschnitt 6 belegte Untergrenze die Aussage (3). Die gleiche Rechnung bis $k$ funktioniert auf der vollen Menge mit abgeschnittenem Abstand. Ungeschnittene Momente über mögliche unendliche Werte werden nicht behauptet.

## 6. Untergrenze für die Gruppe im erweiterten Bereich

Wir erweitern die Konstruktion aus Projektbeitrag 2707161. Es genügt, für hinreichend großes $V$ zu arbeiten. Kleinere $V$ folgen aus der Monotonie von $\mathcal S_V$ durch Einsetzen eines festen größeren Wertes.

### 6.1 Viele Rückwärtsklassen

Sei $l=\lceil7L\rceil$ und $F^*(y)$ der größte Faktor aller legalen Rückwärtswörter ab $y$ bis Länge $l$. Diese Wörter verwenden Verdoppeln oder $z\mapsto(2z-1)/3$ bei Ganzzahligkeit. Ein Wort der Länge $j$ mit $a$ ungeraden Inversionen an Positionen $h_i$ liefert den Ursprung
$$
 (y-R)/F_j,\qquad
 R=\sum_{i=1}^a 3^{i-1}2^{-h_i}=\tfrac13\sum_i F_{h_i}.
$$
Es ist auf genau einer Klasse modulo $3^a$ legal, da die Endkongruenz auch die früheren durch Reduktion impliziert. Die Zähler $2^jR$ bestimmen bei festem $j,a$ das Wort durch sukzessives Ablesen der kleinsten Zweierbewertung.

Für ein festes großes $A$ gilt bei gleichverteiltem Rest modulo $3^l$
$$
 \Pr\{V<F^*(y)\le AV\}\gg V^{-2}. \tag{14}
$$
Hier die Argumentation nach der Zählertechnik aus [Paper 249](https://rstation.ai/problems/collatz/papers/249). Unter $\mathbb P_1$ hat das Wort Gewicht $P(w)=3^a4^{-j}=3^{-a}F_j^2$. Bei erster Überschreitung von $V$ liegt der Faktor in $(V,3V/2]$. Da $7\mu>1$, wird das Niveau mit Wahrscheinlichkeit $1-o(1)$ bis $l$ überschritten. Sei $\tau$ die bei $l$ abgeschnittene Stoppzeit. Mit dem mittleren Multiplikator $5/4$ folgt
$$
 \mathbb E\sum_{i<\tau}F_i=4(\mathbb EF_\tau-1)\le6V.
$$
Samt Stoppfaktor bleibt die Erwartung unter $8V$. Behalte echte Überschreitungen mit Summe der Faktoren an ungeraden Inversionen höchstens $32V$. Das Gesamtgewicht ist für große $V$ mindestens $1/2$.

Sei $Z$ die Zahl der für das Ziel legalen behaltenen Wörter. Dann $\mathbb E Z\gg V^{-2}$. Ordne überlappende Paare nach Einsenzahl. Das erste Wort habe Länge $j$ und $a$ Einsen. Die $a$-te Eins im zweiten liegt bei $j+e$, $e\ge0$, da eine frühere Ankunft den maximalen Stoppfaktor überträfe. Für dieses zweite Präfix gilt $2^{j+e}R/3^a\le(32/3)2^e$, denn sein Faktor ist der des ersten Wortes mal $2^{-e}$. Die erste Zielklasse legt den Zähler modulo $3^a$ fest. Somit gibt es $O(2^e)$ mögliche Präfixe je $e$, mit Gewicht je $4^{-e}P(w)$. Ihre Fortsetzungen zum ersten Überschreiten sind präfixfrei. Die Schnittmasse ist höchstens das Gewicht des zweiten vollständigen Wortes geteilt durch $V^2$. Summation ergibt $\mathbb E Z^2\ll V^{-2}$. Cauchy–Schwarz liefert $\Pr(Z>0)\gg V^{-2}$. Die Masse beliebiger erster Überschreitungen von $AV$ ist höchstens $(AV)^{-2}$. Damit folgt (14).

### 6.2 Ganze Ziele und lange Ankünfte

Wähle für jede Klasse in (14) Ziele mit
$$
 \tfrac54 XF^*(y)<y<\tfrac74 XF^*(y).
$$
Der kleinste Ursprung $x$ bis Länge $l$ liegt in $(X,7X/4)$, da $R\le(3/2)^l=o(X)$ und $x\le y/F^*(y)$. Fixiere eine ganze Zahl $q$ mit $2^q>128 A$. Verlange zunächst exakt $q$ Halbierungen ab $y$, danach ab dem ungeraden Wert $y/2^q$ während $n=\lceil8L\rceil$ weiterer Schritte Höchstfaktor höchstens 16 und Endfaktor kleiner als $1/V$. Diese Bedingungen kosten nur einen konstanten Faktor der dyadischen Klassen. Unter fairen Bits beträgt der Ausschluss wegen des Maximums höchstens $1/16$ nach der Martingalschranke, der Ausschluss am Ende ist $o(1)$ wegen $8(1-b/2)>1$, und die erste Eins hat Wahrscheinlichkeit $1/2$. Unter den Bedingungen liegen alle verkürzten Werte ab $y/2^q$ unter $VX/2$ und der letzte unter $X$, da auch $(3/2)^n=o(X)$.

Die gemeinsame Periode ist
$$
 3^l 2^{q+n}\ll_A V^{7b+8}=o(X)
$$
wegen $(7b+8)\cdot0{,}052<1$. Der chinesische Restsatz und die Intervalllängen $\gg XV$ liefern $\gg X/V$ verschiedene Ziele.

Falls ein kleinerer Start $y$ erreicht, wähle den letzten Wert $w<x$ vor dieser Ankunft. Die Restlänge $j$ ist größer als $l$. Bis $p$ gilt $V/2<F_j<4AV$. Für $l<j\le k$ liefert (5) und der Gewichtswechsel
$$
 \ll_A (X/V)\sum_{j>7L}\mathbb P_1(S_j\le L+\log_2(4A))
 =o(X/V).
$$
Denn $\mu>1/7$. Für $k<j\le p$ greift dieselbe exponentielle Reserve wie in (7), da die konstante Verschiebung der Schwelle für große $k$ unschädlich ist. Jedes Paar $(w,j)$ legt sein Ziel fest. Bei $j>p$ kostet jeder Überlebende höchstens ein Ziel. Während der anfänglichen Halbierungen nimmt die exakte Zweierbewertung ab, danach bleiben die Werte bis zum Unterschreiten von $X$ zu klein für ein zweites Ziel. Nach dem Unterschreiten wäre $w$ kein letzter kleinerer Wert. Der Verlust ist höchstens $U_X(p)=o(X/V)$ nach (13) im behaupteten Bereich.

Die verbleibenden Ziele haben paarweise verschiedene kleinste Ursprünge über alle Zeiten. Andernfalls läge auf derselben Bahn zwischen zwei Zielen ein Wert unter $X$, selbst ein kleinerer Ursprung des zweiten Ziels. Ein gewöhnliches Treffen vor Ankunft beim Ziel wäre auch hier nach gegebenenfalls einer Halbierung ein verkürztes Treffen bis zum Ziel. Folglich $B(x)\ge y>Vx$. Damit ist die Untergrenze bewiesen.

## 7. Rechenkontrolle und Einschränkungen

Die folgenden Tests prüfen zwei endliche Schnittstellen. Für die Zählung der Restklassen werden alle Starts der Intervalle $[2^k,2^{k+1})$ und drei zusätzliche Wortlängen betrachtet. Für das Einmaligkeitslemma werden aus tatsächlich berechneten Bahnen künstliche Zielmarken gewählt, die von keinem anderen Start des Intervalls bis zum Horizont erreicht werden und von denen aus innerhalb des verbleibenden Fensters ein Wert unter $X$ folgt. Der Test sucht je Besucher höchstens 1 000 weitere Schritte. Er verwendet weder die asymptotische Höhenbedingung noch eine Annahme über längere Zeiten.

| $k$ | Geprüfte Klassen im Rundungstest | Marken bei Horizont $k$ | Zugeordnete Besucher | Marken bei Horizont $k+2$ | Zugeordnete Besucher |
|---:|---:|---:|---:|---:|---:|
| 10 | 13 984 | 388 | 2 | 397 | 2 |
| 12 | 56 640 | 1 600 | 13 | 1 623 | 12 |
| 14 | 226 304 | 6 489 | 31 | 6 562 | 30 |

Insgesamt sind es 296 928 geprüfte Klassen. Im ersten Entwurf fehlte in der Auswahl der Besucher die Voraussetzung $w<x$. Das führte zu einem fehlgeschlagenen Test. Die korrigierte Auswahl prüft $w<x$ und verlangt alle folgenden Werte bis zur Ankunft mindestens $x$. Es gab danach keine widersprüchliche Zuordnung. Der Code prüft keine Aussage über unendliche Bahnen und keine Voraussetzung der externen Entropieabschätzung.

Die eigentliche Verbesserung gegenüber 2723009 besteht im symmetrischen Ausschluss kurzer Besucher, der einmaligen Zuordnung langer Besucher sowie der expliziten Berücksichtigung der Rundung für $j>k$. Der stärkere Exponent in (13) stammt aus dem externen Resultat, das schon in der früheren eigenen Notiz zur linearen Trefffrist in einem anderen Kontext verwendet wurde. Für eine Prüfung sind neben [Paper 28](https://rstation.ai/problems/collatz/papers/28) insbesondere die Abschnitte 3 bis 6 von 2723009 erforderlich.

~~~python
from math import log2, sqrt, log
def T(x):
    return (3*x+1)//2 if x%2 else x//2

def path(x,j):
    yield x
    for _ in range(j):
        x=T(x)
        yield x

# Finite injection check. Work with synthetic marks from all surviving
# prefixes, not just the asymptotic high peaks.
def charge(X,h,offset):
    starts=range(X,2*X)
    paths={x:list(path(x,h)) for x in starts}
    owners={}
    for x,p in paths.items():
        for y in set(p):
            owners[y]=x if y not in owners else 0
    marks={}
    for x,p in paths.items():
        for i in range(min(offset,h)+1):
            if owners[p[i]]==x and min(p[i+1:])<X:
                marks[p[i]]=x
                break
    charged={}
    for w in range(X//2+1,2*X):
        p=list(path(w,h))
        if min(p[1:])<=w: continue
        v=p[-1]
        low=min(p[1:])
        for j in range(1,1001):
            v=T(v)
            low=min(low,v)
            if low<X:break
            if v in marks and w<marks[v]<=low:
                x=marks[v]
                assert w not in charged or charged[w]==x
                charged[w]=x
    return len(marks),len(charged)

def lifting(k,extra,N):
    X=2**k
    residue={}
    tests=visits=0
    for x in range(X,2*X):
        u=list(path(x,N))
        a=sum(y%2 for y in u[:-1])
        y=u[-1]
        for j in range(k+1,k+extra+1):
            for g in range(a+1,j+1):
                mod=3**g
                key=(x%2**N,j,g)
                bucket=residue.setdefault(key,{})
                bucket[y%mod]=bucket.get(y%mod,0)+1
    for (u0,j,g),bucket in residue.items():
        a=sum(y%2 for y in list(path(u0,N))[:-1])
        p=3**(g-a)
        n=X//2**N
        assert len(bucket)==min(p,n)
        for count in bucket.values():
            assert count in (n//p,(n+p-1)//p)
            if (2**N)*p<=16*2**j:
                assert count*p<=n*(1+16*2**(j-k))
                tests+=1
                visits+=count
    return tests,visits

b=log2(3); mu=3*b/4-1; rho=(1+sqrt(3))/2**1.5
assert (7*b+8)*.052<1 and 15*.052<.8
assert 2*(mu-.052)**2/b**2/log(2)>.021
assert -log2(rho)>.05
for k in (10,12,14):
    print(k,lifting(k,3,k//2),charge(2**k,k,1),charge(2**k,k+2,2))
~~~
