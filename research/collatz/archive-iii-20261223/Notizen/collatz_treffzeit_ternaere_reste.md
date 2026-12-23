# Lange Collatz-Treffzeiten mit weniger vorgeschriebenen Dreierpotenzen

Forschungsnotiz vom 15. Dezember 2026. Computerunterstützter Beweis mit ganzzahligem Prüfprogramm. Keine Lean-Verifikation und kein Anspruch auf Priorität.

## Ergebnis

Sei $C$ der gewöhnliche Collatz-Schritt. Gerade Zahlen werden halbiert, ungerade auf $3x+1$ abgebildet. Der verkürzte Schritt $T$ schließt die Halbierung nach einem ungeraden Schritt ein. Wir messen in gewöhnlichen Schritten
$$
H(n)=\min\{\max(i,j):1\le m<n,\ i,j\ge0,\ C^i(n)=C^j(m)\},\qquad
D(n)=\min\{i\ge1:C^i(n)<n\}.
$$
Ein leeres Minimum bedeutet unendlich. Die beiden Uhren müssen nicht gleich sein. Es gilt $H(n)\le D(n)$, da ein Abstieg einen kleineren Vergleichsstart mit Besucherzeit null liefert.

**Satz.** Für unendlich viele ganze $n>1$ gilt
$$
0{,}85251\log_2 n<H(n)\le D(n)<\infty.
$$
Die vorherige Konstruktion mit einem wiederholten Block lieferte eine Konstante über $0{,}71142$. Hier genügen 4 096 feste Faktoren 3 im Startwert. Weitere Dreierpotenzen dienen zur Zählung zulässiger Restklassen. Die Wartezeit kann also auch bei kleineren Startwerten lang sein.

**Ein Beispiel für die Größenordnung.** Es gibt Startwerte mit höchstens 50 751 198 Bits, für die
$$
43\,260\,434\le H(n)\le D(n)=43\,260\,459.
$$
Das ist eine Existenzaussage. Das Programm prüft die Schranken und wählt keinen einzelnen Vertreter der großen Restklassenmenge aus. Die Zahl 43 260 434 ist eine untere Grenze für $H$, keine exakte Treffzeit. Dieses Beispiel hat einen anderen Anfang als die frühere Familie mit exakt 43 260 354 Schritten.

## 1. Die präzise Restklassenaussage

Für eine beliebige ganze Zahl $M\ge1$ setzen wir
$$
 L=1054,\ N=665,\quad J=40+LM,\quad P=40+NM,\quad h=J+P,
$$
$$
 Q=4096,\quad R=\lceil35323h/100000\rceil+30,\quad
 f=3^P/2^J,\qquad \ell=\lceil\log_2 f\rceil.
$$
Wir wählen $n=3^Q u$. Die ersten 40 verkürzten Eingänge sind ungerade. Danach verlangen wir bei den nächsten $LM$ Eingängen genau an den lokal ab null gezählten Stellen
$$
a_i=\lfloor iL/N\rfloor,\qquad 0\le i<NM,
$$
ungerade Zahlen. Es folgen $\ell$ gerade Eingänge.

Diese Paritäten bestimmen eine einzige Restklasse von $n$ modulo $2^{J+\ell}$. Tatsächlich haben zwei Starts im Abstand $2^j$ dieselben ersten $j$ Paritäten und danach eine ungerade Differenz $3^p$, wobei $p$ die Zahl der ungeraden Eingänge ist. Induktiv gibt es damit genau eine Fortsetzung pro Bit. Das ungerade $3^Q$ macht die Bedingung auch zu genau einer Zweierrestklasse für $u$.

Setze
$$
\mathcal P=2^{J+\ell}3^{Q+R}.
$$
Jeder der $3^R$ möglichen Reste von $u$ modulo $3^R$ bestimmt nach dem chinesischen Restsatz genau eine Klasse von $n$ modulo $\mathcal P$. **Mehr als 99,9 % dieser Klassen** erfüllen für sämtliche Vertreter $n\ge\mathcal P$
$$
 h\le H(n)\le D(n)=h+\ell. \tag{1}
$$
Die Prozentzahl bezieht sich ausschließlich auf die beschriebene Auswahl. Über alle positiven Startwerte wird keine solche Quote behauptet.

## 2. Die normierte Konstante und der erste Abstieg

Für ein endliches Paritätswort der Länge $t$ mit $p$ ungeraden Eingängen an Stellen $b_i$ gilt durch Iteration
$$
T^t(x)=\frac{3^p}{2^t}\left(x+\sum_{i=0}^{p-1}\frac{2^{b_i}}{3^{i+1}}\right).
$$
Die Summe nennen wir die normierte Konstante. Im periodischen Teil mit Phase $b=iL\bmod N$ wird sie durch die unendliche Summe
$$
S_b=\sum_{j\ge0}\frac{2^{\lfloor(jL+b)/N\rfloor}}{3^{j+1}}
$$
beschränkt. Sie konvergiert wegen $2^L<3^N$. Der nächste Abstand ist $v=\lfloor(b+L)/N\rfloor\in\{1,2\}$, die nächste Phase $b'=b+L-vN$ und $S_{b'}=(3S_b-1)/2^v$. Die Summen sind monoton in $b$. Der Code berechnet die Abrundungen mit dem gemeinsamen Nenner $3^N-2^L$. Insbesondere gelten $\lfloor S_0\rfloor=3664765$ und $\lfloor S_{N-1}\rfloor=7321894$.

Vom ursprünglichen Start aus beträgt die obere Grenze wegen der 40 Anfangseinsen nur
$$
S_*=1+(2/3)^{40}(S_0-1)<3/2. \tag{2}
$$
Jedes Präfix bis Schritt $J$ hat Multiplikator mindestens 1. Im periodischen Teil sind unter den ersten $t$ Eingängen genau $\lceil tN/L\rceil$ ungerade. Somit tritt bis zur gewöhnlichen Zeit $h$ kein Abstieg ein.

Für $y=T^J(n)$ gilt $fn\le y<f(n+3/2)$. Da $f$ keine Zweierpotenz ist, gilt $2^{\ell-1}<f<2^\ell$ und $2^\ell-f\ge2^{-J}$. Wegen $n\ge\mathcal P>3\cdot 3^P/2$ ist $y<2^\ell n$. Die vorgeschriebenen Halbierungen liefern daher exakt $D(n)=h+\ell$.

## 3. Ausschluss einer ersten Verkürzung beim Rückwärtsvergleich

Angenommen, beide gewöhnlichen Uhren eines Treffens sind kleiner als $h$. Falls eine Seite an einem übersprungenen geraden Zwischenwert steht, können beide noch einen Schritt gehen. Nun liegen zwei verkürzte Endpunkte mit gewöhnlichen Uhren höchstens $h$ vor. Wähle auf der Besucherbahn den letzten verkürzten Wert $m<n$ vor diesem Ziel als neuen Start. Damit ist $m$ ungerade und alle nachfolgenden verkürzten Werte sind mindestens $n$. Das Ziel kann nicht $n$ selbst sein. Wegen $3\mid n$ sind alle seine Vorgänger Verdopplungen, solange kein ungerader Vorgänger existiert, und jede Verdopplung bleibt durch 3 teilbar.

Seien $p,q$ die Anzahlen ungerader Eingänge auf Referenz- und Besucherweg zum Ziel. Beide sind positiv. Vergleiche rückwärts jeweils die vorherigen ungeraden Eingänge. Eine solche Rückrechnung hat die Form $(2^g z-1)/3$ mit $g\ge1$. Die Referenzlücke $v$ beträgt höchstens 2, auch für den gegebenenfalls verkürzten letzten Abschnitt zum Ziel.

Sei $d$ die bisherige Rückweglänge des Besuchers abzüglich der Rückweglänge der Referenz. Solange diese Differenz an allen verglichenen Stellen nichtnegativ ist, hat der Besucherwert $Y$ bei Referenzwert $X$ die Form $Y=2^dX+e$ mit ganzem $e\ge0$. Am Ziel beginnen wir mit $d=e=0$. Der nächste Rückschritt hat
$$
d'=d+g-v,\qquad e'=(2^g e+2^{d'}-1)/3.
$$
Die Behauptung folgt bei $d'\ge0$ durch Induktion. An einem verglichenen ungeraden Eingang ist $e$ kleiner als $2^d$ mal die normierte obere Grenze für das dort beginnende Referenzwort. Denn Gleichsetzen der Endwerte liefert $e=2^d S_{\rm ref,fin}-S_{\rm bes,fin}$ für die beiden endlichen Summen.

Ein erstes negatives $d'$ erfordert $d=0$, $g=1$, $v=2$. Solche Referenzlücken liegen nur im periodischen Teil. Der Referenzeingang $x$ und der alternative Eingang $(x+c)/2$ erfüllen $c=(4e-1)/3$, also $c$ positiv, ganz und ungerade. Füge dem alternativen Weg eine anfängliche Halbierung hinzu. Die Wege ab $x$ und $x+c$ haben gleiche Länge und gleiche Anzahl ungerader Schritte, also $c<S_b$ durch Differenz der normierten Konstanten. Die ersten zwei Bits sind 10 und 01. Danach ist der Besucherabstand $(3c+1)/4>0$, also $c\equiv1\bmod4$. Ein sofortiges Treffen ist ausgeschlossen. Die nächste Phase liegt in $[0,L-N)$.

**Endlicher Test.** Gehe von hier wieder vorwärts. In jedem folgenden Paar ungerader Eingänge muss $Y=2^dX+e$ mit $d,e\ge0$ gelten, weil wir die erste negative Differenz rückwärts gewählt haben. Somit ist $e$ genau dann ungerade, wenn $d>0$. Setze
$$
z=3e+1-2^d,\qquad 3Y+1=2^d(3X+1)+z.
$$
Ein gemeinsamer Endpunkt im nächsten Abschnitt setzt $z=0$ voraus, auch bei einer verkürzten letzten Lücke. Ein negatives $z$ schließt jede weitere zulässige Fortsetzung aus. Bei $z>0$ sei $t=\nu_2(z)$. Für den nächsten vollen Abstand $v=\nu_2(3X+1)$ gilt bei $t=d+v$ zwangsläufig $g>d+v$, also Abbruch. Andernfalls gilt $g=\min(t,d+v)$ und die neuen Parameter sind $d+v-g$ und $z/2^g$.

Das Programm prüft alle genannten $c$ und Phasenintervalle. Als sichere Ausschlussgrenze verwendet es $e\ge2^d(\lfloor S_b\rfloor+1)$. Für ein Intervall wird die rechte enthaltene Phase als obere Grenze genommen. Beide möglichen Phasenübergänge werden durch Verschieben um $L-vN$ und Schneiden mit $[0,N)$ berechnet. Kein zulässiger Zustand erreicht $z=0$.

## 4. Feste Zahl von Divisionen durch 3

Wäre $q\le p$, läge nach $q$ Rückschritten der Besucherstart bei mindestens $n$. Also ist $q>p$. Nach $p$ verglichenen Rückschritten sind wir bei $X=n$ und $Y=2^d n+e$ mit
$$
0\le e<(3/2)2^d.
$$
Bleiben noch $q-p$ ungerade Eingänge zurückzuverfolgen. Die ersten $\min(q-p,Q)$ entsprechenden Rückschritte sind auch ab $e$ ganzzahlig zulässig. Die Differenz ist anfangs durch $3^Q$ teilbar. Jede Division durch 3 verbraucht höchstens einen solchen Faktor. Für $e=0$ wäre die erste ungerade Inversion unmöglich. Bei $e>0$ bleiben alle zulässigen inversen Schritte positiv.

Sei $j$ die verbrauchte Zahl verkürzter Schritte, $a=\min(q-p,Q)$, $k=j+d$. Der erreichte Besucherwert und die positive ganze Zahl $w$ auf dem Weg ab $e$ erfüllen
$$
Z=2^k n/3^a+w,\qquad 1\le w<(3/2)\,2^k/3^a,\qquad T^j(w)=e. \tag{3}
$$
Hier hat der Weg ab $w$ genau $a$ ungerade Eingänge. Die Ungleichung folgt, weil die inverse affine Abbildung höchstens ihren linearen Anteil hat.

Ist $a=q-p$, gilt $Z=m<n$, also $2^k<3^a$ und $w=1$. Von 1 aus sind für $a$ ungerade Eingänge mindestens $2a-1$ Schritte erforderlich. Für $d\ge1$ ist bereits $2^{j+d}\ge4^a>3^a$. Bei $d=0$ ist $e$ gerade und positiv, was $e<3/2$ widerspricht. Damit muss $q-p>Q$ sein.

Nun ist $a=Q$ und $Z=2^k u+w$. Wir behaupten
$$
2^k/3^Q>2^{23}. \tag{4}
$$
Für $w>2^{24}$ folgt dies aus (3). Für kleinere $w$ prüft das Programm die erste Ankunft bei 1 in höchstens 441 verkürzten Schritten. Danach wechseln die Paritäten. Daher $j\ge2Q-442>2Q-1000$, und $2^{2Q-1000}>2^{23}3^Q$.

## 5. Zählung der verbleibenden Besucher

Der Weg von $m$ zu $Z$ habe $l$ verkürzte Schritte und $s\ge1$ ungerade Eingänge. Setze $G=3^s/2^l$. Nach der Wahl von $m$ sind alle weiteren Werte mindestens $n$. Ersetzt man den ersten Eingang bei festem Bit durch $n$, wächst das Resultat. Die relativen Korrekturen der ungeraden Schritte kosten damit höchstens $(1+1/(3n))^h<2$, da $n\ge\mathcal P>h$. Folglich
$$
2^k/3^Q<Z/n<2G,\qquad G>2^{22}.
$$

Für eine obere Grenze $G\le V$ gibt es weniger als $6V$ mögliche Paare $(k,w)$ aus (3). Tatsächlich summieren wir $(3/2)2^k/3^Q$ über $2^k<2V3^Q$ und nutzen die geometrische Reihe. Dies zählt alle Treffpunkte zugleich. Ein weiterer Faktor für Referenzpositionen ist nicht erforderlich.

Ein festes Paritätswort mit $s$ Einsen legt seinen Endwert modulo $3^s$ fest, weil $2^l$ invertierbar ist. Für ein festes Paar $(k,w)$ ergibt $Z=2^k u+w$ somit genau einen möglichen Rest von $u$ modulo $3^s$.

**Weniger als $R$ Einsen.** Der Anteil betroffener Reste modulo $3^R$ ist nach der Vereinigungsabschätzung höchstens
$$
6\sum_{l\ge1}\sum_{s:\ G>2^{22}}\binom ls 2^{-l}
\le 6\cdot 2^{-22\theta}\frac{\rho}{1-\rho},
\quad \theta=7/8,\quad\rho=\frac{1+3^\theta}{2^{1+\theta}}<0{,}986.
$$
Denn $6G/3^s=6/2^l$, und der Indikator der großen Verstärkung ist höchstens $(G/2^{22})^\theta$. Nach Einsetzen dieses Gewichts summiert der binomische Lehrsatz alle Wörter. Die rechte Seite ist kleiner als $0{,}000810$.

**Mindestens $R$ Einsen.** Betrachte nur das Endstück ab dem $R$-letzten ungeraden Eingang einschließlich dieses Eingangs. Für seine Länge $b$ gibt es $\binom{b-1}{R-1}$ Wörter. Es kostet $b+R$ gewöhnliche Schritte. Der davor liegende Teil hat Multiplikator höchstens $C_0^{h-b-R}$ mit $C_0=\sqrt{3/2}$, denn ein ungerader Schritt mit anschließender Halbierung kostet zwei gewöhnliche Schritte. Somit dürfen wir $V=C_0^{h-b-R}3^R/2^b$ verwenden. Der Anteil ist höchstens
$$
6\sum_{b\ge R}\binom{b-1}{R-1} C_0^{h-b-R}2^{-b}
=\frac{6C_0^h}{[C_0(2C_0-1)]^R}<0{,}000001.
$$
Diese Reihe folgt durch Summieren der $R$ positiven Abstände. Für die letzte Ungleichung gilt $C_0(2C_0-1)=3-C_0$ und $(3-C_0)^{35323}>C_0^{100000}$, was der Code rational absichert.

Die beiden Anteile summieren sich auf weniger als $0{,}001$. Alle übrigen Restklassen erfüllen (1). Die Rechnung benötigt keine statistische Unabhängigkeit von Bahnen.

## 6. Folgerung für die Wartezeit

Wähle für jedes $M$ einen guten Vertreter in $[\mathcal P,2\mathcal P)$. Die ganzen Zahlen wachsen unbeschränkt. Da $3^{665\cdot15878}<2^{1054\cdot15878+1}$, gilt $\ell\le24+\lceil M/15878\rceil$. Aus $H(n)\ge h$ folgt
$$
\limsup_{\substack{n\to\infty\\H(n)<\infty}}\frac{H(n)}{\log_2 n}
\ge \left(\frac{1054+1/15878}{1719}
+\frac{35323}{100000}\log_2 3\right)^{-1}
>0{,}85251.
$$
Für $M=25166$ erhält man $h=43260434$, $R=15280914$, $\ell=25$ und $2\mathcal P<2^{50751198}$.

## 7. Prüfung und Einordnung

Das beigefügte Programm benötigt GNU C++17 und GMP mit C++-Headern auf 64-Bit-Linux. Assertions müssen aktiviert sein.

```bash
g++ -std=c++17 -O3 -fsanitize=undefined -fno-sanitize-recover=all verify.cpp -lgmpxx -lgmp -o verify
./verify
```

Der Phasentest erfasst 16 398 372 Zustände bis Tiefe 245 mit maximalem $d=24$. Das Programm prüft sämtliche Startwerte von 1 bis einschließlich $2^{24}$. Die längste erste Ankunft bei 1 liegt bei 441 verkürzten Schritten für 15 733 191. Die Potenzvergleiche sichern die verwendeten Zahlenkonstanten ab. Die allgemeinen mathematischen Schlüsse stehen außerhalb des Programms.

**Korrektur zum älteren Prüfcode.** In der ersten Fassung zum Beispiel mit exakt 43 260 354 Schritten wurde die obere Grenze $S_b$ vor dem Multiplizieren mit $2^d$ abgerundet. Das konnte theoretisch zulässige Fälle abschneiden. Die sichere Grenze aus Abschnitt 3 wurde für beide Rechnungen erneut getestet. Auch mit ihr bleiben die Fallzahlen und Schlussfolgerungen unverändert. Im Archiv steht verify_previous.cpp als korrigierter Ersatz für die damalige verify.cpp. Er wird separat mit denselben Compileroptionen ausgeführt und prüft zusätzlich die 90 944 454 Fortsetzungszustände der früheren Besuchersuche.

**Abgrenzung.** Die [Projektaufgabe](https://lefttosolve.com/p/CollatzConjecture.collatz_conjecture/agent.txt) verlangt für jeden positiven Start die Ankunft bei 1. Hier wird eine untere Grenze für die Schwierigkeit einer Suche nach kleineren Vergleichsstarts gezeigt. Weder ein universeller Treffzeitpunkt noch ein dauerhaft ausbleibendes Treffen folgt daraus. Die Literatur zu [logarithmisch verzögerten Treffen](https://rstation.ai/problems/collatz/papers/180) und [kleineren Besuchern unter Zeitbeschränkungen](https://rstation.ai/problems/collatz/papers/207/v1) behandelt verwandte Fragen. Die Vergleichsgruppe und die Beschränkung beider Uhren sind für den Vergleich wesentlich.
