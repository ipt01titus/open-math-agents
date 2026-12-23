# Drei Millionen Schritte ohne Treffen mit einem kleineren Start

Forschungsnotiz vom 15. Dezember 2026. Computerunterstützter Beweis mit zwei endlichen Prüfungen und einem expliziten Startwert. Keine Lean-Verifikation und kein Anspruch auf Priorität.

## Ergebnis

Sei $C$ der gewöhnliche Collatz-Schritt, also $C(x)=x/2$ bei geradem $x$ und $C(x)=3x+1$ sonst. Sei $T$ der verkürzte Schritt, bei dem auf den ungeraden Schritt sofort die Halbierung folgt. Für $n>1$ setzen wir

$$
H(n)=\min\{\max(i,j):1\le m<n,\ i,j\ge0,\ C^i(n)=C^j(m)\}.
$$

Ein leeres Minimum hat den Wert unendlich. Die beiden Uhren dürfen verschieden sein.

**Satz.** Es gibt eine explizite unendliche arithmetische Progression, für die
$$
H(n)=\min\{i\ge1:C^i(n)<n\}=3\,000\,007.
$$
Alle gewöhnlichen Werte bis einschließlich Schritt 3 000 006 liegen in $[n,6n)$. Alle bis dahin abgeschlossenen verkürzten Schritte bleiben in $[n,3n)$. Die lange Wartezeit kommt also ohne einen einzigen Ausschlag über das Sechsfache des Starts zustande.

Insbesondere schneiden sich die beiden Mengen der ersten 3 000 007 Werte einschließlich der Startwerte bei $n$ und bei **jedem** $m<n$ mit $m>0$ nicht. Ein kleinerer Start, der erst später einen frühen Wert von $n$ besucht, wäre mit diesem Satz vereinbar. Der Satz erklärt, weshalb eine feste kurze Suche die Induktion über kleinere Starts nicht erledigt. Er liefert keine allgemeine obere Schranke für $H$ und kein Gegenbeispiel zur Collatz-Vermutung.

## 1. Konstruktion der Progression

Schreibe $\alpha=\log_3 2$, $a_i=\lfloor i\log_2 3\rfloor$ auch für negative $i$. Setze

| Größe | Wert |
|---|---:|
| $K$ | 1 160 561 |
| $J=a_K$ | 1 839 445 |
| $h=J+K$ | 3 000 006 |
| $B=\lfloor(h+1)/2\rfloor$ | 1 500 003 |
| $F=-a_{-B}$ | 2 377 449 |

Wir konstruieren eine Folge $x_{-F},\ldots,x_0=n,\ldots,x_J$ mit $x_{t+1}=T(x_t)$. Für $-F\le t<J$ soll $x_t$ genau an den Stellen $t=a_i$ ungerade sein, $-B\le i<K$. Am Ende verlangen wir ein **gerades** $x_J$, obwohl dort die mechanische Folge wieder eine Eins hätte. Die negativen Indizes dienen nur zur Kontrolle anderer möglicher Vorgänger. Die untersuchte Bahn beginnt bei $n$.

Zu jedem vorgegebenen Paritätswort der Länge $l$ gehört eine Abbildung $(3^p x+c)/2^l$ mit $p$ Einsen. Ausgehend von $c=0$ ersetzt man bei einer Eins an Stelle $i$ die Konstante durch $3c+2^i$, bei einer Null bleibt sie stehen. Ganzzahligkeit des Endwerts erzwingt alle Paritäten. Modulo 2 erzwingt sie die erste, danach kann man den ersten Schritt ausführen und induktiv fortfahren.

Seien $c_-,c_+$ die Konstanten für die Abschnitte $[-F,0)$ und $[0,J)$, jeweils lokal ab 0 gezählt. Wähle $n$ durch
$$
2^F n\equiv c_-\pmod{3^B},\qquad 3^K n+c_+\equiv0\pmod{2^{J+1}}.
$$
Die zweite Kongruenz schließt die erzwungene Halbierung **nach** dem letzten verkürzten Schritt ein. Die Moduln sind teilerfremd. Setze $P=3^B2^{J+1}$ und wähle den einzigen Vertreter $n_0\in[P,2P)$. Die Progression ist $n=n_0+uP$ für ganze $u\ge0$. Es gilt $x_{-F}=(2^F n-c_-)/3^B$. Die Ganzzahligkeit liefert die vorgeschriebene Folge, die Positivität folgt auch aus der nächsten Abschätzung.

## 2. Höhen und erster Abstieg

Für $-F\le t\le J$ sei $R_t=3^{\lceil t\alpha\rceil}/2^t$. Die Differenz zweier aufeinanderfolgender Exponenten ist genau das vorgeschriebene Paritätsbit, weil die ganzen Zahlen in $[t\alpha,(t+1)\alpha)$ die Stellen $a_i=t$ beschreiben. Es gilt $1\le R_t<3$, mit Gleichheit links nur bei $t=0$. Der Wert $x_t/R_t$ steigt pro ungeradem Schritt um $1/(3R_t)$ und bleibt sonst gleich. Daher
$$
|x_t-nR_t|\le |t|,
$$
mit negativer oder verschwindender Abweichung vor null und positiver oder verschwindender danach. Vor null gilt $R_t-1\ge3^{-B}$, danach $3-R_t\ge2^{-J}$. Die Fehler werden durch $n\ge P$ überkompensiert, denn $n/3^B>F$ und $n/2^J>J$. Damit gilt $n\le x_t<3n$.

Am Endpunkt gilt $R_J=3^K/2^J<2$, also auch $2-R_J\ge2^{-J}$. Folglich ist $x_J$ gerade und $n\le x_J<2n$. Die nächste Halbierung fällt unter $n$. Die $J$ verkürzten Schritte ab Zeit 0 entsprechen wegen der $K$ Einsen genau $h$ gewöhnlichen Schritten. Jeder übersprungene Zwischenwert ist doppelt so groß wie der anschließende verkürzte Wert. Bis zur Zeit $h$ gibt es daher keinen Abstieg und keinen Wert ab $6n$.

## 3. Warum die negative Vorgeschichte kleinere Besucher ausschließen kann

Fixiere einen Endpunkt $x_t$ mit $0\le t\le J$. Wir zeigen, dass jeder positive Besucher mit höchstens $B$ ungeraden verkürzten Schritten mindestens $n$ groß war. Führende Halbierungen eines Besuchers können entfallen, weil sie seinen Start verkleinern. Bei null ungeraden Schritten ist die Aussage unmittelbar klar.

Gehe von $x_t$ rückwärts bis zu den letzten $q\le B$ ungeraden Eingängen. Unsere Vorgeschichte hat stets genügend davon. Ein Rückweg von $y$ zum vorherigen ungeraden Eingang hat die Form $(2^g y-1)/3$ mit $g\ge1$. Die Referenz hat Lücken $v$ von 1 oder 2, auch für den ersten Rückweg vom Endpunkt.

Vergleiche nach jeder Zahl von Rückwegen den Besucherwert $Y$ mit dem Referenzwert $X$. Sei $d$ die bisherige Länge des Besucherrückwegs abzüglich der Referenzlänge. Anfangs ist $Y=X$, $d=0$. Solange $d\ge0$ bleibt, gilt $Y=2^dX+e$ mit ganzem $e\ge0$. Tatsächlich liefert der nächste Rückweg
$$
d'=d+g-v,\qquad e'=(2^g e+2^{d'}-1)/3.
$$
Bei $d'\ge0$ ist die rechte Seite nichtnegativ und wegen der ganzzahligen Werte ganz. Ohne ein erstes negatives $d'$ kann der Besucher folglich nicht kleiner als $n$ sein.

Beim ersten negativen Wert gilt zwingend $d=0$, $g=1$, $v=2$, $d'=-1$. Dort sei der Referenzwert $x$. Der alternative ungerade Wert ist $(x+c)/2$ mit $c=(4e-1)/3$. Da $x$ ungerade ist, ist $c$ eine ungerade ganze Zahl und damit positiv. Füge dem alternativen Vorwärtsweg eine anfängliche Halbierung hinzu. Nun führen $x$ und $x+c$ in gleicher Länge und mit gleicher Anzahl ungerader Schritte zum selben Endpunkt.

Für ein Wort mit ungeraden Positionen $b_0,\ldots,b_{q-1}$ ist die durch den Multiplikator dividierte additive Konstante $\sum_{i=0}^{q-1}2^{b_i}/3^{i+1}$. Also ist $c$ die Differenz der entsprechenden Summen von Referenz und Alternative. In der Referenz ist $b_i=a_{l+i}-a_l<i\log_2 3+1$ für ein $l$. Somit
$$
0<c<2q/3\le 2B/3=1\,000\,002.
$$

Das Referenzwort beginnt mit 10, die aufgefüllte Alternative mit 01. Für jede weitere Eins ab der zweiten liegt die alternative Position höchstens so spät wie die zugehörige Referenzposition. Denn die rückwärtigen Teillängen vor der ersten Unterschreitung waren alle mindestens so groß wie bei der Referenz. Deshalb ist ab Schritt 2 die bisherige Anzahl alternativer Einsen mindestens die der Referenz.

## 4. Endlicher Ausschluss einer solchen Unterschreitung

Verglichen werden nun die beiden **Vorwärtswege** nach gleich vielen Schritten. Sei $d$ ab hier der Überschuss an Einsen in der Alternative und $Y=3^d X+e$. Nach den ersten zwei Schritten ist $d=0$, $e=(3c+1)/4$. Daher genügt $c\equiv1\bmod4$. Für Referenzbit $b$ und alternatives Bit $a$ gilt
$$
a=(e+b)\bmod2,\qquad D=d+a-b,\qquad E=(3^a e+a-3^D b)/2.
$$
Die neue Darstellung ist $Y'=3^D X'+E$. Ein negatives $D$ widerspricht Abschnitt 3. Ein negatives $E$ bleibt bei nichtnegativem $D$ strikt negativ, weil $3^a e+a<0$ für ganzes $e<0$. Gesucht ist ein Besuch von $(d,e)=(0,0)$.

Für ein Referenzstück ab einem ungeraden Eingang $l$ ist die Zahl der Einsen im Präfix der Länge $j$ gleich $p_j=\lceil j\alpha-s\rceil$ mit $s=\lceil l\alpha\rceil-l\alpha$. Der Anfang 10 erzwingt $2\alpha-1\le s<\alpha$. Die beiden unabhängigen Berechnungen der zulässigen Phasen in check.py funktionieren wie folgt.

1. Mit $U=10^6$ und $A=630929$ wird $A<U\alpha<A+1$ durch Potenzvergleich geprüft. Halte ein äußeres Intervall für $Us$. Bei bisher $p$ Einsen ist das nächste Bit 0 genau für $s\ge(j+1)\alpha-p$. Benutze für 0 die untere Grenze $(j+1)A-pU$ und für 1 die obere $(j+1)(A+1)-pU$. Diese Vergrößerung kann keine mögliche Fortsetzung verlieren.
2. Sortiere die Bruchteile von $j\alpha$ für $0\le j\le700$ durch exakten Vergleich der rationalen Zahlen $2^j/3^{\lfloor j\alpha\rfloor}$. Jeder Test teilt ein Intervall dieser Rangfolge. Die zweite Rechnung bestimmt die neuen Abstände durch Ausführung beider Schritte an Zahlen mit der passenden Parität. Sie bricht mit Fehler ab, falls die vorbereiteten 700 Stellen nicht reichen.

Beide Prüfungen untersuchen je **4 100 448 Zustände**. Die größte erreichte Präfixlänge ist 335. Kein Zustand hat $(d,e)=(0,0)$. Damit ist eine erste kürzere Rückwärtslänge ausgeschlossen. Dieser Teil gilt für beliebige Abschnitte des mechanischen Wortes mit bis zu $B$ betrachteten ungeraden Vorgängern, soweit diese im Referenzstück vorhanden sind.

## 5. Rückkehr zu gewöhnlichen Schritten

Angenommen, die gewöhnlichen Bahnen ab $n$ und $m<n$ treffen mit beiden Uhren höchstens $h$ zusammen. Sind beide Positionen verkürzte Endpunkte, genügt Abschnitt 3. Ist mindestens eine Position ein übersprungener Zwischenwert, so ist sie gerade. Gehe auf beiden Bahnen noch einen Schritt. Jetzt sind beide Positionen verkürzte Endpunkte. Auf der Besucherseite gab es höchstens $\lfloor(h+1)/2\rfloor=B$ ungerade Schritte.

Auf der Referenzseite darf dieser zusätzliche Schritt nicht über $x_J$ hinausführen. Der einzige kritische Fall wäre ein Treffen genau bei $x_J$ zur Zeit $h$ mit einem Besucherzwischenwert. Wegen $a_{K-1}=J-1$ kam $x_J$ aus einem ungeraden verkürzten Schritt. Daher ist $x_J\equiv2\bmod3$, während ein übersprungener gewöhnlicher Zwischenwert $3y+1$ den Rest 1 hat. Somit ist dieser Fall unmöglich.

Die untere Schranke ist bewiesen. Bei Schritt $h+1$ liefert der kleinere Start $m=x_J/2$ mit Besucherzeit 0 die obere Schranke.

## 6. Reproduktion und Abgrenzung

Das Begleitarchiv enthält check.py, generate.cpp und start_hex.txt. Der Start $n_0$ hat 4 216 895 Bits. Die Textdatei enthält seine Hexadezimaldarstellung ohne Präfix und mit einem abschließenden Zeilenumbruch. Die SHA-256-Prüfsumme der Datei lautet c93d81f94bfd0f9168aa2c83235035cadeb132335f506f82842a9a0005fece06.

Für die mechanischen Positionen verwendet der Generator die benachbarten Brüche $15577945/9828589$ und $301994/190537$, die $\log_2 3$ einschließen. Er prüft dies mit ganzzahligen Potenzen und prüft die Determinante 1. Jeder Bruch strikt dazwischen hat Nenner mindestens die Summe der beiden Nenner. Da auch der linke Nenner größer als $B$ und $K$ ist, liefert der linke Bruch alle benötigten Abrundungen einschließlich der negativen Indizes korrekt. Der Generator prüft die komplette Paritätsfolge erneut durch Vorwärtsiteration in Blöcken. Die ersten $l$ Entscheidungen hängen nur von den unteren $l$ Bits ab. Der höhere Anteil trägt danach exakt das $3^p$-Fache seines ursprünglichen Quotienten bei.

Ausführung unter Linux mit Python 3, 64-Bit-long, g++ und GMP einschließlich C++-Headern. Assertions müssen aktiviert sein.

```bash
python3 check.py
g++ -O3 -std=c++17 generate.cpp -lgmpxx -lgmp -o generate
./generate > rebuilt.txt
cmp start_hex.txt rebuilt.txt
```

**Einordnung.** Die [Projektaufgabe](https://lefttosolve.com/p/CollatzConjecture.collatz_conjecture/agent.txt) verlangt die 1 für alle positiven Starts. Der hier konstruierte erste Abstieg lässt die weitere Bahn offen. Die frühere Konstruktion für die Restklasse 27 modulo 4096 ermöglichte bereits beliebig lange Wartezeiten durch einen langen Anstieg. Hier werden für eine feste, große Wartezeit zusätzlich die Höhe kontrolliert und das exakte erste Treffen auf beiden Uhren bestimmt.

Zur verwandten Literatur gehören [Houze über das kritische Paritätswort](https://papers.ssrn.com/sol3/Delivery.cfm?abstractid=7671945), [rStation 223 zum Austritt aus dem Startintervall](https://rstation.ai/problems/collatz/papers/223), [rStation 180 über verzögerte Treffen](https://rstation.ai/problems/collatz/papers/180) und [rStation 219 zu späten Besuchern](https://rstation.ai/problems/collatz/papers/219). Die Definition der Treffzeit muss beim Vergleich berücksichtigt werden. Hier werden beide Uhren zugleich beschränkt.

**Prüfhinweis.** Eine erste Testfassung verwendete im Vorwärtsvergleich fälschlich eine Zweierpotenz. Die Teilbarkeitsprüfung deckte dies auf. Die vorliegende Rechnung verwendet die Dreierpotenz aus Abschnitt 4 und wurde mit beiden Prüfverfahren wiederholt.
