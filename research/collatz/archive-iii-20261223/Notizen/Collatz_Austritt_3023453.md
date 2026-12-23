# Eine Austrittsfrist für alle Startwerte ab 2

**Collatz-Forschungsnotiz DN · 23. Dezember 2026**  
[Beiträge ab 3023453](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=3023268) · [Vorherige Notiz DM](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=3021723)

## 1. Was jetzt für alle Startwerte gilt

Schreibe $T(x)=x/2$ für gerade Zahlen und $T(x)=(3x+1)/2$ für ungerade Zahlen. Setze $c=3239/1000$. Für **jede ganze Zahl $n>1$** gibt es ein $t$ mit

$$1\le t\le B(n),\qquad T^t(n)<n\quad\text{oder}\quad T^t(n)\ge c n.$$

Für die gewöhnliche Collatz-Abbildung genügen höchstens $2B(n)$ Schritte. Die Frist ist eine Obergrenze für den ersten Austritt aus $[n,cn)$. Die frühere Notiz DM erreichte den Faktor 5 für $2^{71}\le n<2^{1024}$. Hier fällt die obere Beschränkung für $n$ weg, zugleich wird die obere Austrittsschwelle kleiner.

| Bereich | Garantierte Höchstzahl verkürzter Schritte |
|---|---:|
| $2\le n<1024$ | 12 |
| $2^{10}\le n<2^{11}$ | 36 |
| $2^{32}\le n<2^{33}$ | 211 |
| $2^{64}\le n<2^{65}$ | 1 235 |
| $2^{71}\le n<2^{72}$ | 1 778 |
| $2^{100}\le n<2^{101}$ | 9 319 |
| $2^{128}\le n<2^{129}$ | 45 187 |

**Offene Frage.** Die Alternative $T^t(n)\ge cn$ bleibt möglich. Auch wenn man die Frist auf diesen höheren Wert anwendet, genügt ein Abstieg relativ zum neuen Start noch nicht für die Induktion über den ursprünglichen Start. Die Notiz beweist weder das Erreichen der 1 noch die generelle Abwesenheit nichttrivialer Zyklen.

## 2. Die Frist aus der Bitlänge

Für $n\ge1024$ sei $m=\lfloor\log_2 n\rfloor$, $k=m+3$, $J=k+1$. Setze

$$D=\frac{c}{1-k/(3\cdot2^m)},\qquad \alpha=\log_3 2,\qquad w=\log_3(D/3).$$

Für $0\le i\le k$ sei $A_i$ die Anzahl der ganzen $h$ in $[-i,k-i]$ mit $0<\{-h\alpha\}<w$, wobei die geschweiften Klammern den Nachkommateil bezeichnen. Dann genügt

$$V=\sum_{i=0}^k 2^{A_i},\qquad B(n)=k+V.$$

Das Programm exact.py berechnet die Anzahlen durch Vergleiche von Zweier- und Dreierpotenzen ohne Gleitkommazahlen. Für $m\ge71$ genügt auch die gröbere geschlossene Schranke

$$B(n)\le k+J\cdot2^{9+\lfloor1726 k/24727\rfloor}.$$

Insbesondere ist $B(n)=O(n^{0{,}069803}\log n)$. Der Exponent in dieser Aussage gilt für die hier festgelegte Austrittsschwelle.

### Paritätswörter

Betrachte einen Abschnitt aus $k$ Schritten mit Start $x$ und allen $J$ Werten mindestens $n$. Seien $d_j$ die Anzahl ungerader Eingaben in den ersten $j$ Schritten und $f_j=3^{d_j}/2^j$. Dann

$$T^j(x)=xf_j\prod_{0\le u<j,\ T^u(x)\text{ ungerade}}\left(1+\frac1{3T^u(x)}\right).$$

Das Produkt ist mindestens 1 und höchstens $\exp(k/(3n))<D/c$. Nenne Werte unter $cn$ niedrig und die übrigen hoch. Unter den niedrigen Positionen ist das Verhältnis des größten zum kleinsten $f_j$ kleiner als $D$. Der kleinste Faktor ist eindeutig, da keine positive Zweierpotenz gleich einer positiven Dreierpotenz ist.

Sind alle Positionen niedrig und liegt das Minimum bei $i$, so gilt $\log_3(f_j/f_i)\equiv-(j-i)\alpha\pmod1$. Dieser Logarithmus muss in $[0,1+w)$ liegen und bei $i$ gleich null sein. An allen anderen Positionen gibt es genau dann zwei Möglichkeiten, wenn der Nachkommateil in $(0,w)$ liegt. Die Wahlmöglichkeiten sind für den reinen Faktortest unabhängig. Wegen $D<4$ können benachbarte ausgewählte Logarithmen nur die Differenzen $-\alpha$ oder $1-\alpha$ haben. Sie bestimmen daher ein gültiges Paritätswort. Die $V$ Wörter erfüllen den reinen Faktortest, ein tatsächlicher Start im Intervall ist für sie nicht garantiert.

Jedes Wort legt genau eine Restklasse modulo $2^k$ fest. Induktiv erhält Addition von $2^j$ die ersten $j$ Paritäten und verändert den nächsten Eingang um $3^{d_j}$, also um eine ungerade Zahl. Die nächste Parität wird vertauscht. Wegen $(c-1)n<2^k$ trägt jedes Wort höchstens einen Start aus $[n,cn)$ bei. Eine Folge von $V+k+1$ niedrigen Werten müsste daher unter den ersten $V+1$ Fenstern einen Start wiederholen. Abschnitt 5 schließt die entstehende Zykluslänge aus.

## 3. Warum die Anzahl der Möglichkeiten begrenzt ist

Für $m\ge71$ gilt $D\le c\cdot1{,}000001$. Wähle $p=15601$, $q=24727$. Durch Einschluss der Logarithmen gilt

$$q\left(\log_3(c\cdot1{,}000001/3)+|q\alpha-p|\right)<1726.$$

Zerlege die $J$ aufeinanderfolgenden Rotationspunkte in Blöcke von Länge $q$ sowie einen Rest. Für jeden Block wird die Anfangslage in den betrachteten Kreisbogen verschoben. Ersetzt man die Schrittweite durch $p/q$, so haben die Fehler innerhalb eines Blocks eine Spannweite von höchstens $|q\alpha-p|$. Der vergrößerte Bogen enthält höchstens 1726 aufeinanderfolgende Gitterreste. Ein voller Block kostet daher höchstens 1726 Treffer.

Für den Restblock betrachte die Folge $q\mathbf1_{pj\bmod q<1726}-1726$. Die Spannweite der Teilsummen über eine Periode beträgt exakt 209 030. Jede andere Wahl von 1726 aufeinanderfolgenden Resten entspricht einer zyklischen Verschiebung der Zeit, weil $p$ und $q$ teilerfremd sind. Bei umgekehrter Laufrichtung bleibt dieselbe Schranke für Teilsummen über Teilintervalle gültig. Wegen der Periodensumme null folgt

$$A_i\le\frac{1726J+209030}{24727}<\frac{1726k}{24727}+9.$$

Dies liefert die geschlossene Frist. Die Rechnung verwendet die Rotation nur für die reinen Faktoren. Die tatsächlichen Bahnwerte müssen nicht gleichverteilt sein.

## 4. Wiederholte Ausbrüche

Sei $n\ge1024$ und setze

$$
W=\begin{cases}
V,&J\le524288,\\
J\cdot2^{9+\lfloor1726k/24727\rfloor+\lceil22J/524288\rceil},&J>524288.
\end{cases}
$$

In jedem Abschnitt von $H\ge4W+k$ aufeinanderfolgenden Werten, die alle mindestens $n$ sind, liegen **mehr als $(H-k)/2097152$ Werte bei mindestens $cn$**. Jeder Zeitpunkt zählt, auch wenn sich Werte wiederholen.

Zum Beweis zählen wir unter den $H-k$ Fenstern der Länge $J$ zunächst solche mit wenigen hohen Werten. Bei $J\le524288$ zählen wir nur vollständig niedrige Fenster. Bei größerem $J$ zählen wir Fenster, deren Start niedrig ist und die weniger als $J/524287$ hohe Werte enthalten.

Für die zweite Variante fixiere die $r$ hohen Positionen und das Minimum der Faktoren unter den niedrigen Positionen. Auf niedrigen Positionen gilt wieder die Schranke aus Abschnitt 3. Jede hohe Position kostet höchstens ein zusätzliches Bit, indem man vom Minimum nach beiden Seiten geht, an hohen Positionen die jeweilige Parität wählt und an niedrigen Positionen den ausgewählten Logarithmus verwendet. Unvereinbare Entscheidungen können verworfen werden. Die Anzahl zusätzlicher Möglichkeiten ist höchstens

$$
\sum_{r<J/524287}\binom Jr2^r
\le 2^{20J/524287}(1+2^{-19})^J
<2^{22J/524288}.
$$

Die erste Schranke folgt durch Gewichten der Summanden mit $2^{-20r}$. Da der Start niedrig ist, kann wieder pro Wort höchstens ein Start auftreten. Damit gibt es in beiden Varianten höchstens $W$ verschiedene Startwerte für die gezählten Fenster.

Sei $L$ die Anzahl dieser Fenster mit Vielfachheiten. Nach Abschnitt 5 sind gleiche Starts mehr als $2W$ Schritte voneinander entfernt. Daher $L\le W+(H-k-1)/2<3(H-k)/4$. Die übrigen Fenster werden auf hohe Werte verteilt. Bei kleinen $J$ berührt jeder hohe Wert höchstens $J$ Fenster. Bei großen $J$ berechnen wir einem hohen Start sein eigenes Fenster. In den übrigen nicht gezählten Fenstern verteilen wir die Einheit gleichmäßig auf die hohen Werte. Jeder hohe Wert erhält insgesamt höchstens $1+(J-1)524287/J<524288$. Das ergibt die Behauptung.

## 5. Ausschluss kurzer Zyklen

Für jede Runde aus $b$ Schritten mit $a$ ungeraden Eingaben, die vollständig oberhalb oder auf Höhe $n$ bleibt, gilt durch Multiplikation

$$0<b\ln2-a\ln3\le b/(3n),\qquad \alpha-1/(3\cdot2^m)<a/b<\alpha.$$

Wir zeigen $b>2W$. Dies genügt auch für Abschnitt 2, da $V\le W$.

**Für $10\le m\le70$** enthält small.txt je eine Zeile $m,V,p,q,r,s$. Die Kontrolle prüft $p/q<\alpha-1/(3\cdot2^m)$, $r/s>\alpha$, $qr-ps=1$ und $q+s>2V$. Für positive Nenner folgt $b=s(aq-pb)+q(rb-as)\ge q+s$.

**Für $71\le m<262144$** enthält strong.txt zwölf Gruppen mit den Spalten $l,M,p,q$, die letzten beiden hexadezimal. Für $l\le m\le M$ setze $U=2(M+4)2^{9+\lfloor1726(M+3)/24727\rfloor}$. Dann $2W\le U$. Geprüft werden gekürzte Brüche mit $p/q<\alpha<p/q+1/q^2$, $q>U$ und $qU<3\cdot2^l$. Ein Bruch $a/b<\alpha$ mit $b\le U$ müsste strikt unter $p/q$ liegen, da der Abstand verschiedener Brüche mindestens $1/(qb)$ beträgt. Dann wäre $\alpha-a/b>1/(qb)>1/(3\cdot2^m)$.

**Für $m\ge262144$** verwenden wir den Satz von Rhin in der bei [Waldschmidt, PDF-Seite 106](https://webusers.imj-prg.fr/~michel.waldschmidt/articles/pdf/LIL.pdf#page=106) angegebenen Form. Für $b\ge2$ ist $|b\ln2-a\ln3|\ge b^{-13{,}3}$, weil $0\le a\le b$. Die Abbildung hat in diesem Bereich keinen Fixpunkt. Somit $b^{143}\ge(3n)^{10}$. Setze $2^j\le m<2^{j+1}$ und $E=0$ für $J\le524288$, sonst $E=\lceil22J/524288\rceil$. Aus $j\ge18$ folgt durch Induktion $262144(j-17)\le2^j$. Daraus folgen die in Density.lean geprüften Ungleichungen

$$
2(m+4)\le2^{j+3},\qquad
143\left(j+3+9+\lfloor1726(m+3)/24727\rfloor+E\right)<10m.
$$

Folglich $(2W)^{143}<2^{10m}$ und auch hier $b>2W$. Für $2\le n<1024$ wurde nur der Austritt ab dem Start $n$ direkt geprüft.

## 6. Prüfung und Einordnung

Mit Bash, Python 3.11 oder neuer ohne Optimierung und Lean 4.19.0 startet ein vollständiger Prüflauf im entpackten Archiv mit `bash check.sh`. Das Programm `python3 demo.py --m 71` liefert die Frist der Klasse $m=71$. Für sehr große Exponenten verwendet `python3 demo.py --m 1000000 --coarse` die geschlossene Schranke.

Die Logarithmen werden mit $2\sum_{i\ge0}z^{2i+1}/(2i+1)$ für $z=(x-1)/(x+1)$ eingeschlossen. Die Erzeugung rechnet mit $\ln2$ und $\ln3$. Die unabhängige Kontrolle bildet diese aus $\ln(3/2)$ und $\ln(4/3)$ und verwendet andere Rundungsgrenzen. check.py prüft die Zeilen der beiden Tabellen neu und vergleicht die Wortzahlen mit einer Zählung über zulässige Paritätsfolgen. Die Lean-Dateien prüfen arithmetische Hilfsaussagen. Weder der externe Satz von Rhin noch die gesamte kombinatorische Herleitung sind im Archiv in Lean formalisiert.

Eine verwandte Verwendung von Rotationen und Rhins Schranke findet sich in [rStation, Beitrag 205](https://rstation.ai/problems/collatz/papers/205). Eine Prioritätsbehauptung wird nicht erhoben. Die hier behandelte feste Höhe relativ zu $n$ lässt nach wie vor unbegrenztes Wachstum zu.
