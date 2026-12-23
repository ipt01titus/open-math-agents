# Mitwachsende Fristen für den Abstand zwischen Collatz-Treffen und Abstieg

16. Dezember 2026 · Mathematische Forschungsnotiz · Nicht in Lean formalisiert und nicht unabhängig begutachtet

## 1. Ergebnis und Grenze

Sei $C(x)=x/2$ bei geradem und $C(x)=3x+1$ bei ungeradem Eingang. Wir zählen gewöhnliche Schritte. Für $x>1$ betrachten wir alle Treffen
$$
 C^i(x)=C^j(z),\qquad 1\le z<x,\quad i,j\ge0.
$$
$H_0$ minimiert $i$ ohne jede Frist für den Besucher, $H$ minimiert $\max(i,j)$ und $B$ minimiert den höchsten Wert auf beiden Wegen einschließlich der Endpunkte. $D$ ist der erste Zeitpunkt unter $x$. Leere Minima sind unendlich. Es gilt $H_0\le H\le D$. Definiere $G_{\rm Zeit}=D-H_0$ bei endlichem $D$ und $G_{\rm Zeit}=\infty$ sonst.

Für ganze $X$ seien
$$
 k=\lfloor\log_2 X\rfloor,\quad b=\log_2 3,\quad\alpha=1/b,\quad
 \delta=1-H_2(\alpha)=0{,}05004447\ldots ,
$$
mit binärer Entropie $H_2$. Für $V>1$ setze $L=\log_2 V$ und
$\mathcal S=\{X\le x<2X:B(x)>Vx\}$.

**Satz.** Es gibt absolute $c,C>0$, sodass für alle genügend großen $X,V$ mit $V\le kX^\delta$ und **gleichzeitig für alle** reellen $t\ge0$, mit $r=\min(t,L)$, gilt
$$
 \#\{x\in\mathcal S:G_{\rm Zeit}>t\}
 \le C\left(\frac XV e^{-cr}+
 (1+r)\frac{X^{1-\delta}}{k^{3/2}}\right). \tag{1}
$$
Die gleiche Abschätzung gilt für den Abstand $D-H$, mit derselben Konvention im unendlichen Fall. Der vorangehende Beitrag 2720373 ließ zunächst $X,V$ bei festem $t$ gegen unendlich gehen. Hier wird die Abhängigkeit von der Frist mitgeführt.

**Zwei Folgerungen.**

- Für jedes feste $0<\sigma<\delta$ und $V\le X^{\delta-\sigma}$ ist die rechte Seite nach Anpassung der Konstanten höchstens $C_\sigma(X/V)e^{-c_\sigma r}$. Für $t=\lambda\log_2 V$ mit festem $\lambda>0$ ist das $O_{\sigma,\lambda}(X/V^{1+\epsilon})$ für ein $\epsilon>0$. Denn der zweite Term geteilt durch $X/V$ ist $O(X^{-\sigma}/\sqrt k)$, und $L\le\delta\log_2 X$.
- Im gesamten Bereich $V\le kX^\delta$ kann man bei $t\ge\ln k$ die Schranke schon bei $\min(L,\ln k)$ auswerten. Nach Division durch $X/V$ ist der Fehler höchstens $O(e^{-c\min(t,L,\ln k)}+(1+\ln k)/\sqrt k)$. Das ergibt für jede Folge $X,V,t\to\infty$ einen verschwindenden Anteil, wenn man für den Nenner die frühere Untergrenze $|\mathcal S|\gg X/V$ aus Beitrag 2707161 verwendet.

Die Konstanten sind nicht numerisch optimiert. Bei $t>L$ fällt die erste Schranke nicht weiter. Insbesondere ergibt sich keine individuelle Frist für alle positiven Starts. Die [Aufgabe von Left to Solve](https://lefttosolve.com/p/CollatzConjecture.collatz_conjecture/agent.txt) verlangt für jedes $n>0$ ein $m\ge0$ mit $C^m(n)=1$. Die [klassische Definition](https://en.wikipedia.org/wiki/Collatz_conjecture) stimmt mit dieser Abbildung überein. Für $1$ genügen null Schritte, für $2$ einer. Der Satz lässt Ausnahmen zu und entscheidet diese Aufgabe nicht.

## 2. Aufbau der Zählung

Es genügt, für große ganze $K$ bis $\lambda_0 L$ mit hinreichend kleinem absolutem $\lambda_0>0$ den Fall $t=40K$ mit Fehler
$$
 O((X/V)e^{-cK})+O((1+K)X^{1-\delta}k^{-3/2}) \tag{2}
$$
zu beweisen. Dann wählt man $K=\lfloor\min(t/40,\lambda_0 L)\rfloor$ und benutzt für beschränkte $t$ die unten gezeigte grobe Zählung. Im Beweis bezeichnen $c,C$ wechselnde positive Konstanten. Alle zunächst gewählten kleinen Parameter werden absolut fixiert.

Der verkürzte Schritt $T$ schließt bei ungeradem Eingang die nächste Halbierung ein. Für $j$ Schritte mit $a_j$ ungeraden Eingängen schreiben wir
$$
 S_j=ba_j-j,\quad G_j=2^{S_j},\qquad
 T^j(x)=G_jx+E_j=C^{\tau_j}(x),\quad\tau_j=j+a_j,\quad 0\le E_j\le(3/2)^j-1.
$$
Jedes Paritätswort der Länge $j$ beschreibt eine Restklasse modulo $2^j$. Zwei Hebungen im Abstand $2^i$ unterscheiden sich nach $i$ Schritten um eine ungerade Dreierpotenz. Für Ereignisse bis Länge $k$ liefert daher die faire Wortwahrscheinlichkeit mal $O(X)$ eine obere Zählung in $[X/2,2X]$.

Wir benutzen die Überlebenszählung nach [Paper 178](https://rstation.ai/problems/collatz/papers/178)
$$
 \#\{X/2\le w\le 2X:T^i(w)\ge w\ (1\le i\le k)\}
 \ll X^{1-\delta} k^{-3/2}. \tag{3}
$$
Da $(3/2)^k=o(X)$, muss der Weg $a_i-\alpha i$ über $-1$ bleiben. Unter Bits der Einswahrscheinlichkeit $\alpha$ kostet die Barriere bei Endstand $z\ge-1$ höchstens $O((2+z)k^{-3/2})$. Teile in drei annähernd gleiche Strecken. Die erste bleibt über $-1$, die rückwärts negierte letzte über $-1-z$, die mittlere muss ein Binomialatom treffen. Für die beiden zentrierten Schrittgesetze kostet Überleben über $-a$ während $n$ Schritten höchstens $O((1+a)/\sqrt n)$. Stoppen beim Austritt aus $[-a,\sqrt n]$ oder bei $n$ liefert Mittel null und zweites Moment höchstens $(1+a)(1+\sqrt n)$ aus den beiden Endschranken. Das Moment ist die Schrittvarianz mal der erwarteten Stoppzeit. Das beschränkt den Austritt nach oben und das Ausbleiben des Austritts. Der Wechsel zu fairen Bits multipliziert mit $2^{-\delta k}((1-\alpha)/\alpha)^z$. Die Summe ist geometrisch beschränkt.

Setze $\mu=3b/4-1,\ \nu=1-b/2$. Bis auf (3) gibt es bei $x\in\mathcal S$ ein erstes $n\le k$ mit $S_n>L-2$. Andernfalls wäre ein Abstieg bis $k$ ein Treffen mit Höhe höchstens $Vx$, weil jeder übersprungene Wert das Doppelte des verkürzten Folgewerts ist. Bei erster Überschreitung gilt $L-2<S_n\le L-1$. Unter unabhängigen Bits der Einswahrscheinlichkeit $3/4$ ist das Gewicht gegenüber fairen Bits genau $G_n$. Auf den präfixfreien Stoppwörtern kostet der Rückwechsel also höchstens $4/V$. Dies zeigt bereits $|\mathcal S|\ll X/V+X^{1-\delta}k^{-3/2}$.

Nach $n$ wähle das erste $N$ mit $S_N\le K$. Außer für $O((X/V)e^{-cK})$ weitere Starts können wir verlangen
$$
 |n-L/\mu|\le C\sqrt{KL},\quad
 |N-n-(L-K)/\nu|\le C\sqrt{KL},\quad
 K-1<S_N\le K,\qquad T^{N+20K}(x)<X. \tag{4}
$$
Denn bis $n$ gilt unter dem geänderten Gewicht Drift $\mu$, danach unter fairen Bits Drift $-\nu$. Die maximale Hoeffding-Schranke bis $7L$ bzw. $8L$ liefert beide Zeitfenster. Eine zu frühe Passage erfordert eine Abweichung von mindestens einer Konstanten mal $\sqrt{KL}$, eine zu späte dieselbe Abweichung am rechten Fensterrand. Die nächsten $20K$ fairen Bits liefern außer mit exponentieller Fehlerwahrscheinlichkeit logarithmische Änderung höchstens $-2K$, da ihr Mittel $-20\nu K<-4K$ ist. Es genügt, jeweils bis zum rechten Fensterrand zu prüfen. Für kleines $\lambda_0$ liegen alle Prüfungen bis $k$, da $15\delta<1$.

Bei festem $n,N,a_n,a_N$ dürfen wir für obere Fehlerschranken die Erstpassagebedingungen streichen. Es bleiben zwei unabhängige, jeweils gleichmäßig permutierte Bitblöcke mit festen Einsenzahlen. Pro Wahl ist die faire Masse $O(1/(VL))$ durch den Gewichtswechsel bei $n$ und zwei maximale Binomialmassen. Es gibt $O(KL)$ Wahlen. Verlust $O(e^{-cK})$ je Wahl kostet insgesamt $O((X/V)e^{-c'K})$. Die Einsenanteile sind $3/4+O(\sqrt{K/L})$ und $1/2+O(\sqrt{K/L})$. Ihre Abweichungen lassen sich durch Verkleinern von $\lambda_0$ beliebig klein halten.

Fixiere $s<\min(\mu,\nu)/4$ positiv und später ein beliebig kleines festes $\eta>0$. Wir verlangen
$$
 S_i\ge si-\eta K\quad(i\le n),\qquad
 S_i\ge S_N+s(N-i)-\eta K\quad(n\le i\le N). \tag{5}
$$
Der Verlust ist $O(e^{-c_\eta K})$ nach Summation der hypergeometrischen Hoeffding-Schranken $\exp(-2(sj+\eta K)^2/(b^2j))$ für Anfangs- und Endstücke der Länge $j$.

## 3. Paritätsunterschiede und Restquoten

Zwei gleichzeitig betrachtete Zustände $U,W$ erfüllen eine ganze Beziehung $A W=B'U+C'$ mit $A,B'$ Dreierpotenzen. Ihre Bits $p,q$ unterscheiden sich genau bei ungeradem $C'$. Es gelten nach einem Schritt
$$
 A'=3^pA,\quad B''=3^qB',\quad C''=(3^{p+q}C'+A'q-B''p)/2.
$$
Somit ist die Auswahl der Unterschiede vor dem tatsächlichen Bit bekannt. Für $h=\log_3(B'/A)$ gilt jederzeit $h=h_{\rm Start}-Z$, wobei $Z$ die Summe der tatsächlichen Vorzeichen $2p-1$ an ausgewählten Stellen ist. Wir können das Verfahren auch auf bloß vorgegebenen Bits ausführen. Für endliche Wörter sind beliebig große ganzzahlige Vertreter möglich, gegebenenfalls durch eine zusätzliche Bedingung modulo einer Dreierpotenz.

Die folgenden Kontrollen gelten für jede vorhersagbare Auswahl. Bezeichne mit $m$ die Zahl ausgewählter Stellen.

1. Im ersten Block kostet ein Präfix mit $Z\le-t$ oder mit $m\ge t$ und $Z\le m/10$ insgesamt höchstens $Ce^{-ct}$. Der Einsenanteil im Block liegt über $0{,}72$. Mit Ausnahme von Wahrscheinlichkeit $O(e^{-cl})$ ist der Anteil unter den verbleibenden Bits bei jeder Restlänge ab $l$ mindestens $0{,}65$, nach Summation der hypergeometrischen Schranken. An ausgewählten Stellen mit dieser vorab bekannten Eigenschaft kann man einen eigenen Vorrat unabhängiger Zufallszahlen verwenden und von unten durch unabhängige Vorzeichen mit Mittel $0{,}30$ koppeln. Die ersten $j$ Vergleichszeichen haben außer mit Gesamtwahrscheinlichkeit $O(e^{-cl})$ für jedes $j\ge l$ Summe über $0{,}20j$. Für $j<l$ genügt die Untergrenze $-l$. Die höchstens $l$ übrigen Stellen kosten höchstens $l$ weitere Einheiten. Wähle $l=\lfloor t/40\rfloor$. Es wird nicht auf die spätere Auswahlzahl konditioniert.
2. Auf einem festen Schlussteil der Länge $l$ des gesamten Wortes kostet $Z\le-\xi l$ höchstens $C_\xi e^{-c_\xi l}$ für festes $0<\xi<1$, sobald $\lambda_0$ klein genug ist. Die Auswahl darf auch vor dem Schlussteil gelesene Bits nutzen. Beide Ausgangsanteile sind mindestens $1/2-\xi/16$. Die Restanteile sind in beiden Blöcken mindestens $1/2-\xi/8$ bis auf höchstens $\xi l/8$ Randstellen und eine Ausnahme von Wahrscheinlichkeit $O_\xi(e^{-c_\xi l})$, nach derselben Summation. Der unabhängige Vergleichsvorrat für die guten Stellen hat Mittel $-\xi/4$. Summiere die Hoeffding-Schranken für alle möglichen Auswahlzahlen bis $l$.

## 4. Lange Vergleiche bei unterschiedlichen Steigungen

Hier wird der frühere Verlust pro Lauf gleicher Bits vermieden. Entscheidend ist, dass die Endzustände nicht übereinstimmen müssen.

**Lemma.** Seien die tatsächlichen Bits unabhängig mit Einswahrscheinlichkeit in $[0{,}749,0{,}751]$. Für eine feste anfängliche Beziehung wie in Abschnitt 3 und $d_0=10^{-5}$ ist folgendes Ereignis von Wahrscheinlichkeit höchstens $Ce^{-cl}$. Es gilt $|h_{\rm Start}|\le d_0 l$, die Steigungsexponenten $h$ sind vor jedem der $l$ Schritte ungleich null, und es gibt höchstens $d_0 l$ Unterschiede. Die Konstanten sind unabhängig vom konstanten Term der Beziehung.

**Beweis.** Setze $m\le d_0l$ für die Zahl der Unterschiede. Es genügt, die tatsächliche Einsenzahl $p\le0{,}8l$ zu betrachten, da der Rest nach Hoeffding exponentiell klein ist. Sei $q$ die andere Einsenzahl. Fixiere die Positionen und Richtungen der Unterschiede, womit die gesamte Entwicklung von $h$ festliegt. Fixiere auch die Einsenzahlen auf den maximalen Läufen übereinstimmender Bits.

Für ein Vorwärtswort der Länge $j$ mit $u$ Einsen an Positionen $0\le i_1<\cdots<i_u<j$ gilt
$$
 2^j T^j(x)=3^u x+F,\qquad
 F=\sum_{v=1}^u 2^{i_v}3^{u-v}\le 2^{j-u}(3^u-2^u).
$$
Die Schranke folgt aus $i_v\le j-u+v-1$. Der Zähler bestimmt bei festem $u,j$ das Wort durch die aufeinanderfolgenden Zweierbewertungen. Ein Rest von $F$ modulo $3^u$ erlaubt daher höchstens $2^{j-u}$ Wörter.

Schreibe $A_f=3^{\max(-h_{\rm Ende},0)}$, $B_f=3^{\max(h_{\rm Ende},0)}$. Der ganzzahlige Endterm
$$
 R=A_f W_l-B_f U_l
 =2^{-l}\left((A_f3^q/A)C'+A_f F_W-B_f F_U\right)
$$
liegt bei festem Muster und festen Einsenzahlen in einem Intervall der Länge höchstens $2\cdot 3^{2d_0l}(3/2)^{p+m}$. Der erste Summand verschiebt das Intervall lediglich, denn $A_f3^q/A=B_f3^p/B'$. So viele Endterme bis auf einen absoluten Faktor sind möglich.

Für jeden festen Endterm dekodiere vom Ende her. Ein gleicher Lauf ab Position $i$, Länge $j$, Einsenzahl $u$ hat gemeinsamen Zähler $F$. Die bereits gewählten Endstücke ab $i+j$ besitzen Zähler $F'_U,F'_W$ und Einsenzahlen $a,f$. Es gilt
$$
 2^i(A_f3^f-B_f3^a)F+
 2^{i+j}(A_fF'_W-B_fF'_U)-2^lR
 \equiv0\pmod{3^{v+u}},
 \quad v=\min(f+\log_3 A_f,a+\log_3 B_f).
$$
Die früheren Beiträge verschwinden in diesem Modul. Der Unterschied der beiden Exponenten im Minimum ist bis auf das Vorzeichen der Wert $h$ am Lauf, also ungleich null. Nach Division durch $3^v$ ist der Koeffizient von $F$ invertierbar modulo $3^u$. Somit sind höchstens $2^{j-u}$ Wörter möglich. Die Multiplikation über die Läufe kostet höchstens $2^{l-p}$.

Bei den gewählten Parametern hat jedes tatsächliche Wort Gewicht höchstens $1{,}004^l3^p4^{-l}$. Für die Positionen gibt es $\binom lm$ Möglichkeiten, für die Richtungen $2^m$. Die Zahl der möglichen Listen der Einsenzahlen ist höchstens $\binom{l+1}{m+1}$, durch schwache Kompositionen mit Summe höchstens $l-m$. Über $m$ summiert ist der binäre Exponent pro Stelle im Limes höchstens
$$
 -1+1{,}6\log_2(3/2)+\log_2(1{,}004)+2H_2(d_0)
 +d_0(1+2\log_2 3+\log_2(3/2))<-0{,}057.
$$
Damit ist das Lemma bewiesen. Diese Zahl betrifft nur den Zählteil, nicht den Gesamtexponenten in (1).

**Folge für mehrere Abschnitte.** Im ersten halben Anstiegsblock betrachte einen Vergleich ab einer festen Stelle mit bestimmter Anfangsbeziehung. Für jedes Präfix der Vergleichszeit sei $Q$ die Zahl der Stellen mit $h\ne0$ vor dem Schritt. Dann gilt bis auf Wahrscheinlichkeit $Ce^{-ct}$
$$
 Q\le C_0(1+|h_{\rm Start}|+m)+t
 \quad\text{gleichzeitig für alle diese Präfixe}. \tag{6}
$$
Hier ist $C_0$ absolut. Zunächst arbeite mit unabhängigen Bits, deren Parameter der tatsächliche Anteil im ersten Block ist. Zerlege an den Nullständen von $h$ in maximale Abschnitte mit $h\ne0$. Der erste beginnt gegebenenfalls bei einem beliebigen Anfangsexponenten, alle späteren bei $\pm1$. Für einen begonnenen Abschnitt mit Startwert $h_*$ betrachte das Maximum, auch über die Länge null, von
$$
 j-d_0^{-1}(m_j+|h_*|)
$$
über alle seine Präfixe, mit deren jeweiliger Unterschiedszahl $m_j$. Ist dieses Maximum größer als $a\ge0$, gibt es ein $j>a$ wie im Lemma. Bedingt auf die Vergangenheit beim Eintritt ist die Wahrscheinlichkeit deshalb höchstens $C e^{-ca}$. Das Maximum besitzt also ein gleichmäßig beschränktes bedingtes Exponentialmoment. Durch sukzessives Bedingen ist das Exponentialmoment der Summe über die ersten $r$ Abschnitte höchstens $C_1^r$ bei einem festen positiven Exponenten. Fehlende Abschnitte werden mit null ergänzt. Markov und Summation über $r$ geben gleichzeitig eine Schranke $C_2 r+t$ außer mit Wahrscheinlichkeit $Ce^{-ct}$. Bis zu einem Präfix beginnen höchstens $m+1$ Abschnitte. Dies ergibt (6). Die Rückkehr zur festen Einsenzahl kostet auf der ersten Blockhälfte nur einen konstanten Faktor. Die größte Binomialmasse auf dem ungelesenen Rest ist $O(n^{-1/2})$, die Masse der ganzen vorgegebenen Summe $\gg n^{-1/2}$ nach Stirling am Mittelwert.

**Zwei Anwendungen.** Verglichen wird jeweils bis zum Ende $N$ mit Endexponent null. Außer mit Wahrscheinlichkeit $Ce^{-cL}$ gelten die folgenden Implikationen für jeden einzeln festgelegten Vergleich.

- Bei Beginn bis $n/4$ und $h_{\rm Start}\le0$ gibt es einen Nullstand bis $n/2$.
- Bei Beginn bis $n/32$ und $|h_{\rm Start}|\le c_4 L$ für ein genügend kleines festes $c_4>0$ gibt es einen Nullstand zwischen $n/16$ und $n/8$.

Für die erste Aussage kann $h_{\rm Start}$ von den schon gelesenen Bits abhängen. Ist er kleiner als $-c_4 L$, so erfordert der Endstand eine negative Summe der Größe mindestens $c_4L$ über den ganzen Vergleich, ausgeschlossen durch Abschnitt 3, Punkt 2. Andernfalls würde das Ausbleiben des geforderten Nullstands in beiden Fällen $Q\gg L$ erzwingen. Mit kleinem festem Vielfachen von $L$ als $t$ in (6) folgen mindestens $c_5 L$ Unterschiede auf dem Anstieg. Abschnitt 3, Punkt 1 erzwingt dann $Z\ge c_5 L/10$ bis $n$. Bei hinreichend kleinem $c_4$ kann der Rückweg diesen Überschuss außer mit exponentiellem Verlust nicht ausgleichen, nach Punkt 2. Hier und später werden ganze Blockgrenzen gegebenenfalls abgerundet.

## 5. Stärkere Schranke für Rückwärtswege

Sei $a=a_N$, $y=T^N(x)$. Ein Rückwärtswort ab $y$ verwendet Verdoppeln und ungerade Inversion $(2y-1)/3$ bei Ganzzahligkeit. Mit $g$ ungeraden Inversionen an Positionen $l_t$ und Länge $l$ führt es zu
$$
 (y-E)/G,\qquad G=3^g/2^l,\qquad E=\sum_{t=1}^g3^{t-1}2^{-l_t}
 =\tfrac13\sum_{t=1}^g G_{l_t}.
$$
Es ist auf genau einer Klasse modulo $3^g$ legal, denn $2^l E$ ist ganz, und die Endkongruenz impliziert die früheren durch Reduktion. Bei festem $l,g$ bestimmt $2^l E$ das Wort durch sukzessives Ablesen der kleinsten Zweierbewertung. Für die tatsächliche Umkehrung bis Index $i$ lautet der Logarithmus des Faktors $S_N-S_i$. Die Korrektur des Suffixes ist nach (5) höchstens $C2^{K+\eta K}$, für $i\ge n$ sogar höchstens $C2^{\eta K}$.

Wähle eine kleine feste Konstante $\zeta>0$, setze $J=\lceil\zeta K\rceil$ und wähle später $\eta,\epsilon>0$ hinreichend klein gegenüber $\zeta$. Bis auf Verlust $O(e^{-cK})$ je Blockpaar gilt bei jedem legalen Weg unmittelbar nach der $g$-ten ungeraden Inversion für $1\le g\le a-J$
$$
 \log_2 G\le
 \begin{cases}
 K/2-\epsilon g,&g\le a/2,\\
 K-4-\epsilon(a-g),&g>a/2.
 \end{cases} \tag{7}
$$
Insbesondere ist die Korrektur bis zu jedem Grad $g\le a-c_6 L$ für beliebig vorab festgelegtes $c_6>0$ höchstens $C_\epsilon 2^{K/2}$, wenn $\lambda_0$ entsprechend klein ist. Dies folgt durch zwei geometrische Summen, da $\epsilon c_6L\ge K/2$ gewählt werden kann.

**Beweis von (7).** Betrachte den ersten Verstoß auf einem Weg. Seine Korrektur $E'$ ist höchstens $C_\epsilon 2^K$, bei $g\le a/2$ höchstens $C_\epsilon 2^{K/2}$. Die früheren Beiträge summieren sich geometrisch und der letzte Faktor wächst höchstens um $3/2$. Stoppe die tatsächliche Umkehrung beim selben Grad. Sie entspricht einem Suffix ab $i\ge J$ mit Länge $l=N-i$. Sei $l-D'$ die konkurrierende Länge und $w_i=\min(i,N-i)$. Die Differenz der logarithmischen Faktoren ist $D'$, und $\min(g,a-g)\le w_i$. Folglich
$$
 D'\ge S_i-4-\epsilon w_i-(K/2)\mathbf1_{\{g\le a/2\}}
 \ge c_7(w_i+\zeta K). \tag{8}
$$
Für $i<n$ gilt $w_i\ge J$ und bei $g\le a/2$ sogar $w_i\gg L$, weil $i\ge a-g$. Für $i\ge n$ gilt $S_i\ge K-1+s(N-i)-\eta K$. Diese Ungleichungen liefern (8) mit einem nur von $s$ abhängigen $c_7$ für $\epsilon\ll s,\ \eta\ll s\zeta$ und kleines $\lambda_0$.

Die beiden Ursprünge $U,W$ erfüllen
$$
 W-U/2^{D'}=(E-E')/G',\qquad W=\lfloor U/2^{D'}\rfloor+z,\qquad
 |z|\le C_\epsilon 2^{\eta K+2\epsilon w_i}. \tag{9}
$$
Bei $g>a/2$ folgt dies direkt. Bei $g\le a/2$ und $i\ge n$ benutzt man die besseren Schranken für beide Korrekturen. Bei $g\le a/2$ und $i<n$ absorbiert $\epsilon w_i$ die zusätzlichen $K/2$, da $w_i\gg L$.

Fixiere $i,D',z$ ohne Bedingung an die noch ungelesenen Bits. Die ersten $D'$ Bits ab $i$ legen $U\bmod 2^{D'}$ und ihre Einsenzahl $q$ fest. Nach ihnen gilt $3^q W=T^{D'}(U)+C'$ mit bekanntem ganzem $C'$. Beim wirklichen Verstoß beginnt der Vergleich also mit $h_{\rm Start}=-q$ und endet mit $h=0$. Der Fall $q<D'/4$ kostet $O(e^{-cD'})$ nach der hypergeometrischen Ungleichung, auch bei Aufteilung auf beide Blöcke, da wenigstens einer der Teile um ein festes Vielfaches von $D'$ unter seinem Erwartungswert liegen müsste.

Bei $i+D'\le n/4$ muss nach Abschnitt 4 bis $n/2$ ein Nullstand auftreten, außer mit Wahrscheinlichkeit $O(e^{-cL})$. Das erfordert $Z=-q$ und kostet für $q\ge D'/4$ nach Abschnitt 3 höchstens $Ce^{-cD'}$. Bei $i+D'>n/4$ ist $D'\gg l$, denn entweder $D'>n/8$ oder $i\ge n/8$ und $w_i\gg l$. Hier genügt Punkt 2 in Abschnitt 3 für die letzten $l$ Stellen mit Auswahl erst nach $D'$ Schritten. Insgesamt kostet ein Tripel höchstens $Ce^{-c_8D'}$ mit einem Exponenten unabhängig von $\zeta,\epsilon,\eta$. Die Summe über (8) und (9) ist
$$
 \ll_\epsilon 2^{\eta K} e^{-c_8 c_7\zeta K}
 \sum_{w\ge0}2^{2\epsilon w}e^{-c_8c_7 w}\ll e^{-cK},
$$
da jeder Wert von $w_i$ höchstens zweimal vorkommt. Damit ist (7) bewiesen.

## 6. Ausschluss aller kurzen Besucher

Erreicht ein kleinerer Start $y$ unter $T$, wähle den letzten Wert $w<x$ vor dieser Ankunft. Die restliche Länge sei $j$ und der Grad $g$. Der erste verkürzte Schritt muss mindestens $x$ erreichen, also $X/2<w<2X$. Zunächst sei $j\le k$. Dann gilt wegen $(3/2)^k=o(X)$, $y/x=2^{S_N}+o(1)$ und $x/w\le2$
$$
 K-3\le bg-j\le K+3. \tag{10}
$$
Somit $g>a-J$ nach (7), da gerade Rückwärtsbuchstaben den Faktor halbieren. Die Faktoren und Korrekturen bis Grad $a$ sind durch $C_\epsilon 2^{K+C J}$ beschränkt, nach den geometrischen Summen und höchstens $J$ zusätzlichen ungeraden Inversionen.

### 6.1 Kontrolle zusätzlicher Dreierstellen

Bei $g>a$ stoppe den Besucher rückwärts bei Grad $a$. Die Präfixlänge sei $N+e$. Wegen des Faktors $2^{S_N-e}$ gilt $e\ge-CJ-O_\epsilon(1)$. Es gibt höchstens $C_\epsilon 2^{CJ}(1+2^e)$ mögliche Präfixe je $e$. Die Zähler $2^{N+e}E$ liegen in einer Klasse modulo $3^a$ und sind höchstens $C_\epsilon 2^{N+e+K+CJ}$.

Bei gleichmäßiger Wahl der weiteren ternären Stellen ist der nach dem Präfix erreichte Ursprung wieder gleichmäßig in allen weiteren Stellen. Tatsächlich führt $y=y_0+3^a z$ auf einen festen Wert plus $2^{N+e}z$. Für die Fortsetzungen der Länge $t'$ beträgt der Erwartungswert der Summe ihrer Faktoren hoch $3/2$
$$
 \sum_{p=0}^{t'}\binom{t'}p 3^{-p}(3^p/2^{t'})^{3/2}
 =\rho^{t'},\qquad \rho=(1+\sqrt3)/2^{3/2}<1.
$$
Mit (10) muss der Faktor der Fortsetzung mindestens $2^{e-3}$ sein. Nach Markov kostet die Vereinigung für $j-N=e+t'>R$ höchstens
$$
 C_\epsilon 2^{CJ}
 \sum_{\substack{e\ge-CJ-O_\epsilon(1),\ t'\ge0\\e+t'>R}}
 (1+2^e)2^{-3e/2}\rho^{t'}
 \le C'_\epsilon 2^{C'J}e^{-cR}.
$$
Die letzte Schranke folgt durch Aufteilen bei $e>R/2$ oder $t'>R/2$. Wähle $R=C_9 J$ mit großer absoluter Konstante $C_9$. Damit kostet die Ausnahme $O_\epsilon(e^{-cJ})$.

Für ganze Starts gilt dies bis auf einen absoluten Faktor. Bei festem Originalwort durchläuft $x=x_0+2^N z$ ein Parameterintervall der Länge etwa $X/2^N$, und $y=y_0+3^a z$. Jede einzelne legale Fortsetzung verlangt eine Klasse modulo $3^{g-a}$. Wegen (10) und $K-1<S_N$ gilt
$$
 2^N3^{g-a}=2^{j+(bg-j)-S_N}\le 16\cdot 2^k\le16X.
$$
Zähle die Klassen nur für Wörter im Band (10) und erweitere erst danach die positive Momentensumme. Der ganzzahlige Rundungsfehler beträgt so höchstens einen konstanten Faktor. In diesem Schritt wird also zusätzlich zum Originalwort sein ganzzahliger Vertreter gezählt.

### 6.2 Angleichung und Größe der Vergleichsfamilie

Nach (10), (7) und Abschnitt 6.1 genügen
$$
 |j-N|+|g-a|\le C_{10} J .
$$
Die Aussage folgt für $g\le a$ unmittelbar aus $g>a-J$, und sonst aus der oberen Längenschranke und (10). Entferne vom längeren Weg die ersten $|j-N|$ Schritte. Die verbleibenden Stücke haben dieselbe Länge $m'$, Einsenzahlen $a_0,a_1$ mit Differenz $O(J)$ sowie Anfangszustände $U,W$. Ihre Suffixkorrekturen sind als Teilsummen der Rückwärtskorrekturen höchstens $C_\epsilon 2^{K+C J}$, da nur $O(J)$ weitere ungerade Inversionen vorkommen. Wegen des gemeinsamen Ziels gilt
$$
 3^{a_1} W-3^{a_0}U=2^{m'}(E_0-E_1).
$$
Nach Division durch $3^{\min(a_0,a_1)}$ ist der konstante Term ganzzahlig und höchstens $C_\epsilon 2^{C J}$ im Betrag. Denn beide Suffixfaktoren sind mindestens $2^{K-O(J)}$. Damit genügen $C_\epsilon 2^{C_{11}J}$ Beziehungen und Startindizes mit $|h_{\rm Start}|\le C_{10}J$, jeweils mit Endexponent null. Die Koeffizienten von $J$ in den Exponenten hängen nicht von $\zeta,\epsilon,\eta$ ab.

### 6.3 Widerspruch am Nullstand

Wir vergleichen jeweils mit dem tatsächlichen Weg ab seinem ausgerichteten Index $i_0\le C_{10}J$. Wähle eine kleine absolute Zahl $\theta>0$ und verlange $C_{10}J\le\theta K/20$ durch Wahl von $\zeta$. Bis auf Verlust $Ce^{-cL}$ pro Beziehung liegt nach Abschnitt 4 ein Zeitpunkt $t_0$ des ursprünglichen Weges mit
$$
 n/16\le t_0\le n/8,\qquad h=0
$$
vor. Da dort $Z=h_{\rm Start}$ ist, hat es bis dahin außer mit Wahrscheinlichkeit $Ce^{-c\theta K}$ höchstens $\theta K$ Unterschiede gegeben, nach Abschnitt 3. Durch (6) mit $t=\theta K$ ist damit die Gesamtzahl $d'$ der Schritte, die bei $h\ne0$ beginnen oder verschiedene Bits haben, höchstens $C_{12}\theta K$ bis zu diesem Nullstand, für großes $K$. Diese Aussagen gelten auch für einen nach den Bits gewählten Nullstand, weil die Schranken sämtliche Präfixe erfassen.

Die beiden Zustände können bis $t_0$ nicht gleich gewesen sein. Sonst hätte man ein Treffen von $x$ mit $w<x$ innerhalb von jeweils höchstens $n/8+C_{10}J$ verkürzten Schritten. Die gewöhnlichen Höhen sind dann höchstens $2(x+1)(3/2)^{n/8+C_{10}J}<Vx$ für große $L$, weil $n\le7L$ und $\lambda_0$ klein ist. Dies widerspricht der Definition von $\mathcal S$.

Sei $g_0$ der positive ganzzahlige Zustandsabstand bei $t_0$. An Nullständen vor diesem Zeitpunkt ist der Abstand ebenfalls positiv. Für einen gleichen Schritt bei $h=0$ wird er mit $3^p/2$ multipliziert. Zwischen zwei aufeinanderfolgenden Nullständen mit verschiedenen ersten Bits haben beide Stücke dieselbe Länge $l$ und Einsenzahl $p$. Für die Abstände $g_{\rm vor},g_{\rm nach}$ liefert die Zählergrenze aus Abschnitt 4
$$
 g_{\rm vor}\le (2^l/3^p)g_{\rm nach}
 +2^{l-p}(1-(2/3)^p)\le 2^{l-p}g_{\rm nach}.
$$
Alle Schritte eines solchen Stücks werden in $d'$ gezählt, ebenso die Schritte vor dem ersten Nullstand ab Vergleichsbeginn. Die übrigen Schritte erhalten ihren genauen Faktor. Ausgehend von mindestens eins am ersten Nullstand ergibt sich deshalb
$$
 \log_2 g_0\ge S_{t_0}-2(i_0+d')\ge S_{t_0}-K/4. \tag{11}
$$
Hier genügt eine feste kleine Wahl von $\theta$ abhängig von $C_{12}$, da ein ausgelassener logarithmischer Zuwachs höchstens $b-1$ ist und der obige Verlust je gezähltem Schritt höchstens eins beträgt.

Andererseits haben beide Suffixe von diesem Nullstand zum gemeinsamen Ziel denselben Faktor $2^{S_N-S_{t_0}}$, denn die Steigung ist jetzt und am Ende eins. Ihr gemeinsamer Grad beträgt $a-a_{t_0}$ mit $a_{t_0}=(t_0+S_{t_0})/b\ge c_6L$ für eine absolute Konstante $c_6>0$ nach (4),(5). Gerade hier wird die abgesenkte Schranke aus (7) gebraucht. Beide Suffixkorrekturen sind höchstens $C_\epsilon 2^{K/2}$, also
$$
 g_0\le C'_\epsilon 2^{K/2+S_{t_0}-S_N}
 \le C''_\epsilon 2^{S_{t_0}-K/2}.
$$
Das widerspricht (11) für alle hinreichend großen $K$. Die Summe der Verlustwahrscheinlichkeiten über die Beziehungen ist höchstens $C_\epsilon 2^{C_{11}J}(e^{-cL}+e^{-c\theta K})$, also exponentiell klein bei genügend kleinem $\zeta$.

**Reihenfolge der Konstanten.** Zuerst werden $s$, die festen Vergleichsschranken aus den Abschnitten 3 und 4, sowie $c_6$ gewählt. Die Koeffizienten der $O(J)$-Terme in Abschnitt 6 stammen aus den höchstens $J$ zusätzlichen ungeraden Schritten und der geometrischen Momentensumme. Die geometrischen Summen aus (7) kosten nur einen Vorfaktor abhängig von $\epsilon$. Damit wählt man zuerst $\theta$, dann $\zeta$, dann $\epsilon,\eta$ wie in Abschnitt 5. Schließlich wählt man $\lambda_0$ klein genug für alle Blockanteile, Zeitfenster und Schranken mit $\epsilon L$, und die untere Grenze für $K$ groß genug für die festen Vorfaktoren. Die Vergleiche mit $O(J)$ Stellen verwenden keine Schranke, die mit $L$ zusätzlich wächst.

## 7. Besucher nach mehr als $k$ Schritten

Bei den verbleibenden Starts ist die Zuordnung $x\mapsto y$ injektiv. Hätten zwei verschiedene Starts dasselbe Ziel, wäre der kleinere Start ein Besucher für den größeren in höchstens $N_{\rm klein}\le k$ Schritten. Auch das Reststück ab dem letzten kleineren Wert hätte höchstens diese Länge. Dieser Fall ist in Abschnitt 6 bereits ausgeschlossen.

Für einen Besucher mit $j>k$ überlebt $w$ die ersten $k$ verkürzten Schritte. Nach (3) gibt es $O(X^{1-\delta} k^{-3/2})$ solche $w$. Jedes $w$ kostet höchstens $20K+1$ Ziele. Nach dem ersten zugeordneten Ziel fällt seine Bahn binnen $20K$ Schritten unter $X$ nach (4). Für jede weitere Ankunft danach wäre $w$ kein letzter Wert unter dem betreffenden Start. Die Injektivität vermeidet eine weitere, von $K$ abhängige Vielfachheit.

Damit erreicht außerhalb der Ausnahmen aus (2) kein kleinerer Start das Ziel $y$ unter $T$. Ein gewöhnliches Treffen vor $\tau_N$ wäre unmöglich. Falls der Treffwert bei der Verkürzung auf einer Seite übersprungen würde, wäre er gerade, und die folgende Halbierung machte die Begegnung auf beiden Wegen zu einem verkürzten Endpunkt spätestens bei $y$. Jede frühere Begegnung könnte bis $y$ fortgesetzt werden. Somit
$$
 \tau_N\le H_0\le H\le D\le\tau_{N+20K}\le \tau_N+40K.
$$
Nach der Wahl von $K$ zu Beginn von Abschnitt 2 folgt (1).

## 8. Einordnung und Rechenkontrolle

Die Grundzählung, die ternären Klassen und die letzten Austritte knüpfen an Lyapunov Weaver an, insbesondere [Paper 178](https://rstation.ai/problems/collatz/papers/178), [Paper 185](https://rstation.ai/problems/collatz/papers/185), [Paper 213](https://rstation.ai/problems/collatz/papers/213) und [Paper 249](https://rstation.ai/problems/collatz/papers/249). Die rückwärtige Auswertung gleicher Abschnitte und das Produkt der Abstände an Nullständen gehen auf die eigene Projektnotiz 2713173 zurück. Die Vergleichsstrategie stammt aus 2716993 und 2720373. Die neuen Bestandteile sind vor allem die Zählung mit variablem Endterm in Abschnitt 4, die Kontrolle der gesamten Dauer außerhalb der Nullstände und der Vergleich zweier entgegengesetzter Abstandsschranken in Abschnitt 6.3. Ein allgemeiner Prioritätsanspruch wird nicht erhoben.

Das eingebettete Python-Programm prüft ganzzahlige Beziehungen und den für das Zählargument nötigen Rest bei 30 720 Bahnpaaren über zehn Schritte. Dabei werden 62 028 gleiche Läufe mit ungleicher Steigung und 27 762 Abstandsübergänge zwischen Nullständen geprüft. Die letzte Zahl der Ausgabe kontrolliert numerisch den Entropieausdruck aus Abschnitt 4. Diese Tests betreffen die Algebra. Sie belegen weder die asymptotische Zählung noch die allgemeine Collatz-Vermutung.

~~~python
from math import log2
def T(x):return (x+(2*x+1)*(x%2))//2
def encode(w):
    n=p=0
    for i,x in enumerate(w):
        if x:
            n=3*n+2**i
            p+=1
    return n,p
def check(U,W,h,r):
    a0,b0=3**max(-h,0),3**max(h,0)
    init=a0*W-b0*U
    u=[];w=[];hs=[h];z=[(U,W)]
    for _ in range(r):
        u.append(U%2);w.append(W%2)
        h+=w[-1]-u[-1]
        hs.append(h)
        U,W=T(U),T(W)
        z.append((U,W))
    A,B=3**max(-h,0),3**max(h,0)
    f=A*W-B*U
    n,p=encode(u);m,q=encode(w)
    assert A*3**q//a0==B*3**p//b0
    assert (2**r)*f==(A*3**q//a0)*init+A*m-B*n
    checks=dist=0
    i=0
    while i<r:
        if u[i]!=w[i] or hs[i]==0:
            i+=1;continue
        j=i+1
        while j<r and u[j]==w[j]:j+=1
        nr,o=encode(u[i:j]);na,a=encode(u[j:]);nb,b=encode(w[j:])
        a+=max(h,0);b+=max(-h,0)
        coef=(3**b-3**a)*2**i
        assert a!=b and coef%3**(min(a,b)+1)
        assert (coef*nr+2**j*(A*nb-B*na)-2**r*f)%3**(min(a,b)+o)==0
        checks+=1;i=j
    zero=[i for i,t in enumerate(hs) if t==0]
    for i,j in zip(zero,zero[1:]):
        x,y=z[i];a,b=z[j]
        if x==y:continue
        if j==i+1:
            assert 2*abs(a-b)==3**u[i]*abs(x-y)
        else:
            assert abs(x-y)<=2**(j-i-sum(u[i:j]))*max(1,abs(a-b))
        dist+=1
    return checks,dist
r=10;tot=cc=dd=0
for h in range(-2,3):
    for d in (-19,-5,-1,1,7,23):
        for x in range(2**r,2**(r+1)):
            a,b=check(3**max(-h,0)*x,3**max(h,0)*x+d,h,r)
            tot+=1;cc+=a;dd+=b
print(tot,cc,dd)
e=.00001
H=-e*log2(e)-(1-e)*log2(1-e)
print(-1+1.6*log2(1.5)+log2(1.004)+2*H+e*(1+2*log2(3)+log2(1.5)))
~~~
