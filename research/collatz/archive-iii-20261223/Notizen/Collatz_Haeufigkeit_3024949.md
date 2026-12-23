# Wie oft muss eine Collatz-Bahn mindestens das Dreifache erreichen?

**Forschungsnotiz DO · 23. Dezember 2026**  
[Beiträge ab 3024949](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=3024756) · [Vorherige Notiz DN](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=3023268)

## 1. Eine Aussage über alle langen Abschnitte oberhalb einer festen Grenze

Die verkürzte Abbildung $T$ halbiert gerade Zahlen und ersetzt ungerade $x$ durch $(3x+1)/2$. Sei $n\ge 2^{71}$ ganzzahlig. Definiere

$$m=\lfloor\log_2 n\rfloor,\quad k=m+3,\quad J=k+1,\quad R=3493/50000,\quad B=J\cdot2^{12+\lfloor Rm\rfloor}.$$

Betrachte **beliebige $H\ge B$ aufeinanderfolgende Bahnwerte**, die alle mindestens $n$ sind. Wiederholungen zählen mit. Dann gilt für jede Zeile der Tabelle gleichzeitig

$$\#\{0\le i<H:x_i\ge cn\}>H/P.$$

| Faktor $c$ | Nenner $P$ | Mindestzahl bei $H=4\,915\,200$ |
|---:|---:|---:|
| 3 | 100 | 49 153 |
| 3,05 | 190 | 25 870 |
| 3,1 | 270 | 18 205 |
| 3,15 | 460 | 10 686 |
| 3,2 | 1 200 | 4 097 |
| 3,22 | 2 700 | 1 821 |
| 3,23 | 6 100 | 806 |
| 3,235 | 14 000 | 352 |
| 3,239 | 400 000 | 13 |

Für $2^{71}\le n<2^{72}$ ist $B=4\,915\,200$. Startet die Bahn bei $n$, muss sie also entweder in den ersten $B$ Werten unter $n$ fallen oder alle neun Mindestzahlen erfüllen. Die letzte Spalte zählt Zeitpunkte. Sie sagt nichts über die Anzahl voneinander getrennter Anstiege. Auch ein langer, durchgehender Aufenthalt oberhalb der Schwelle zählt mehrfach. Die Zeilen dürfen nicht addiert werden.

Für denselben Abschnitt sind das arithmetische Mittel größer als $1{,}84n$, das geometrische Mittel größer als $1{,}75n$ und der Mittelwert von $n/x_i$ kleiner als $0{,}6036$. Die Schranken gelten insbesondere für eine ganze Runde eines hypothetischen Zyklus mit Minimum $n\ge 2^{71}$.

## 2. Die Idee der Gewichtung

Ein Abschnitt mit nur wenigen hohen Werten ist schwieriger zu zählen als ein Abschnitt ohne einen einzigen hohen Wert. Wir gewichten daher jedes Fenster von $J$ Werten mit $2^{-sr}$, wobei $r$ die Anzahl der hohen Werte ($x\ge cn$) im Fenster ist. Ein niedriger Wert liegt in $[n,cn)$. Wir zählen nur Fenster mit niedrigem Start. Die Parameter $s$ stehen in Abschnitt 4.

Seien höchstens $H/P$ Werte hoch. Dann haben mindestens $L\ge H-k-H/P\ge0{,}98H$ Fenster einen niedrigen Start. Hier verwenden wir $B\ge100k$. Jeder hohe Wert liegt in höchstens $k$ solcher Fenster, da er dort nicht an der ersten Position stehen kann. Also ist $\sum r\le kH/P$. Aus der Konvexität der Gewichtsfunktion folgt die Untergrenze

$$\sum 2^{-sr}\ge 0{,}98H\cdot 2^{-100sk/(98P)}.$$

Nach Abschnitt 5 haben Wiederholungen einen Abstand größer als $B$. Ein Startwert erscheint höchstens $1+H/B\le2H/B$ Mal. Sei $Z$ eine Obergrenze für die Gewichtssumme bei **verschiedenen** niedrigen Starts. Es genügt

$$\log_2(Z/J)+100sk/(98P)<9+Rk.$$

Denn dann widerspricht die Obergrenze $2HZ/B$ der Untergrenze. Hier nutzt man $12+\lfloor Rm\rfloor>11+Rm$ und $2^{2-3R}>2/0{,}98$.

## 3. Welche Entscheidungen sind frei?

In einem Fenster mit Start $x$ sei $d_j$ die Zahl ungerader Eingaben vor Zeit $j$, $f_j=3^{d_j}/2^j$. Es gilt

$$x_j=xf_j\prod_{0\le u<j,\ x_u\text{ ungerade}}\left(1+\frac1{3x_u}\right).$$

Das Produkt ist mindestens 1 und kleiner als $g=1{,}000001$, da es höchstens $\exp(k/(3n))$ ist. Der kleinste Faktor $f_i$ tritt genau einmal auf. Setze $\alpha=\log_3 2$ und

$$y_j=\log_3(f_j/f_i)=h_j+\theta_j,\quad h_j=\lfloor y_j\rfloor\ge0,\quad \theta_j=\{-(j-i)\alpha\}.$$

Die geschweiften Klammern bezeichnen den Nachkommateil. Bei niedrigen Positionen ist $f_j/f_i<cg$. Deshalb muss $h_j=0$ gelten, außer an den $A$ Positionen mit $0<\theta_j<\log_3(cg/3)$. Hier ist bei niedrigem Wert auch $h_j=1$ möglich. Am Minimum ist $h_i=0$ festgelegt.

Ein Paritätswort der Länge $k$ legt den Start modulo $2^k$ fest. Addition von $2^j$ erhält die ersten $j$ Entscheidungen und ändert den folgenden Wert um eine ungerade Dreierpotenz. Somit wechselt die nächste Parität. Da $cn<2^k$, kann ein Wort höchstens einen niedrigen Start liefern.

**Für $c>3$** fixieren wir $i$ und die Menge der $r$ hohen Positionen. Vom Minimum gehen wir in beide Richtungen. An niedrigen Positionen kennen wir die möglichen Höhen. An hohen Positionen kennen wir bereits einen Nachbarn und es gibt höchstens zwei mögliche Schritte, auch rückwärts. Das ergibt durch Summieren über alle Mengen hoher Positionen

$$Z\le J\cdot 2^A (1+2^{1-s})^J,$$

wobei für $A$ die größte benötigte obere Schranke verwendet wird.

**Für $c=3$** zählen wir zusammenhängende Folgen positiver Höhen. Es gilt $d_j-d_i=e_j+h_j$ mit $e_j=\lceil(j-i)\alpha\rceil$. Eine positive Folge beginnt nach einer Nullhöhe nur dort, wo $e_j=e_{j-1}$ gilt. Dafür gibt es weniger als $0{,}37k+1$ Positionen, weil $\alpha>0{,}63$. Der erste Wert des Fensters liefert eine weitere Möglichkeit, mit $h_0\le1$ wegen des niedrigen Starts.

Eine Folge der Länge $l\ge1$ beginnt mit Höhe 1. Es gibt höchstens $2^{l-1}$ interne Möglichkeiten und höchstens eine Rückkehr auf Höhe null. Außerhalb dieser Folgen sind die Höhen fest. Für $M$ positive Höhen gilt $M\le r+A$. Wir erlauben rechnerisch an jedem möglichen Anfang alle Längen und überschätzen damit die Anzahl. Mit $s=5$ folgt

$$Z\le J\cdot32^A\left(1+\sum_{l\ge1}2^{l-1}32^{-l}\right)^{0{,}37k+2}=J\cdot32^A(31/30)^{0{,}37k+2}.$$

## 4. Kontrolle der neun Zahlenpaare

Setze $p=15601$ und $q=24727$. Der Wert $h$ in der Tabelle ist eine Gitteranzahl und unabhängig von den Höhen $h_j$.

| $c$ | $s$ | $h$ | Spannweite $D$ |
|---:|---:|---:|---:|
| 3 | 5 | 1 | 24 726 |
| 3,05 | 9 | 373 | 110 880 |
| 3,1 | 9 | 739 | 220 836 |
| 3,15 | 10 | 1 099 | 144 050 |
| 3,2 | 11 | 1 454 | 68 032 |
| 3,22 | 12 | 1 594 | 111 768 |
| 3,23 | 14 | 1 664 | 124 006 |
| 3,235 | 15 | 1 698 | 214 504 |
| 3,239 | 19 | 1 726 | 209 030 |

In jeder Zeile gilt $q(\log_3(cg/3)+|q\alpha-p|)<h$. Ersetzt man die Drehung mit Schrittweite $\alpha$ in einem Block der Länge höchstens $q$ durch $p/q$, so beträgt die Spannweite der Fehler höchstens $|q\alpha-p|$. Die jeweilige Anfangslage wird in den Kreisbogen verschoben. Der vergrößerte Bogen enthält höchstens $h$ aufeinanderfolgende Gitterreste.

Die Teilsummen der Folge $q\mathbf1_{pj\bmod q<h}-h$ über eine Periode haben Spannweite $D$. Eine andere Lage der Gitterreste bewirkt nur eine zyklische Zeitverschiebung. Die Periodensumme ist null. Dieselbe Schranke gilt auch bei umgekehrter Laufrichtung. Volle Blöcke und der Restblock liefern also $A\le(hJ+D)/q$.

Für $c=3$ ist $A\le1+k/q$. Das Programm rates.py prüft für diese Zeile $5+2\log_2(31/30)<9$ und $5/q+0{,}37\log_2(31/30)+5/98<R$. Für die anderen Zeilen prüft es mit $u=\log_2(1+2^{1-s})$ die Ungleichungen

$$ (D+h)/q+u<9,\qquad h/q+u+100s/(98P)<R.$$

Damit folgt die in Abschnitt 2 benötigte Schranke. Verwendet werden rationale Einschlüsse für die Logarithmen. Dezimalausgaben dienen nur der Lesbarkeit.

## 5. Abstand gleicher Zustände

Ist ein Zustand nach $b$ Schritten erneut erreicht und gibt es dazwischen $a$ ungerade Eingaben, dann liefert das Produkt aus Abschnitt 3

$$0<b\ln2-a\ln3\le b/(3n).$$

Eine solche Runde oberhalb oder auf Höhe $n$ hat keinen Fixpunkt. Wir zeigen $b>B$.

Bei $71\le m<524288$ enthält periods.txt dreizehn Zeilen $l,M,p,q$, die letzten beiden Zahlen in Hexadezimalschreibweise. Für jede Gruppe $l\le m\le M$ ist $U=(M+4)2^{12+\lfloor RM\rfloor}\ge B$. Die geprüften gekürzten Brüche erfüllen

$$p/q<\alpha<p/q+1/q^2,\qquad q>U,\qquad qU<3\cdot2^l.$$

Wäre $b\le U$, so müsste $a/b$ wegen des Mindestabstands $1/(qb)$ verschiedener Brüche strikt unter $p/q$ liegen. Dann wäre $\alpha-a/b>1/(qb)>1/(3\cdot2^m)$, ein Widerspruch. Das Programm generate.py erzeugt die Zahlen aus $\ln2,\ln3$. Die Kontrolle confirm.py verwendet stattdessen $\ln(3/2),\ln(4/3)$ und eine andere Rundung.

Für $m\ge524288$ verwenden wir [Rhins Schranke in der Darstellung von Waldschmidt, PDF-Seite 106](https://webusers.imj-prg.fr/~michel.waldschmidt/articles/pdf/LIL.pdf#page=106). Danach gilt $b^{-13{,}3}\le b\ln2-a\ln3$, also $b^{143}\ge(3n)^{10}$. Bei $2^j\le m<2^{j+1}$ ist $j\ge19$. Durch Induktion gilt $524288(j-18)\le2^j$. Daraus folgen $m+4\le 2^{j+2}$ und $143(j+2+12+\lfloor Rm\rfloor)<10m$. Damit ist $B^{143}<2^{10m}$. Diese Arithmetik ist in Clock.lean geprüft.

## 6. Mittelwerte und Anwendung auf Zyklen

Setze $t_i=\{\log_3(x_i/n)\}$ und $y_i=3^{-t_i}$. Aus Abschnitt 3 folgt, dass die Phasen innerhalb eines Blocks der Länge $Q$ einem verschobenen regelmäßigen Gitter folgen, mit Fehlerspannweite höchstens $|Q\alpha-p|+Q/(3n)$. Für $(p,Q)=(15601,24727),(665,1054),(53,84)$ gilt dafür jeweils die Schranke $0{,}00002$, $0{,}00005$, $0{,}002$. Je Block weicht der Anteil in einem beliebigen Kreisbogen von dessen Länge höchstens um diese Schranke plus $1/Q$ ab. Zerlege den Abschnitt der Reihe nach in möglichst viele Blöcke jeder Länge. Der letzte Rest hat weniger als 84 Werte. Die Gesamtabweichung ist wegen $H\ge4915200$ kleiner als $0{,}0001$.

Durch Integration der Intervallanteile weichen Mittelwerte monotoner Funktionen der Phase vom Integral höchstens um $0{,}0001$ mal die Spannweite ab. Mehr als ein Prozent der Werte haben $\lfloor\log_3(x_i/n)\rfloor\ge1$. Damit übersteigt das Mittel der Logarithmen zur Basis 3 den Wert $0{,}5099$. Das geometrische Mittel der Bahnwerte ist größer als $1{,}75n$. Das Mittel von $x_i/n$ ist größer als $2/\ln3-0{,}0002+0{,}02>1{,}84$.

Für die Kehrwerte ist das Mittel der $y_i$ kleiner als $2/(3\ln3)+2/30000$. An hohen Positionen mit $x_i\ge3n$ ist $n/x_i\le y_i/3$. Die Summe von $y_i$ über diese Positionen ist mindestens die Hälfte ihrer Anzahl minus 1. Das sieht man durch Gruppieren vom Ende her.

* Bei $y_i\ge1/2$ genügt die Position allein.
* Ist eine Position hoch und $y_i<0{,}61$, ist auch ihr Vorgänger im Abschnitt hoch, sofern vorhanden. Sein Phasenwert liegt zwischen $1{,}5y_i$ und $1{,}501y_i$. Denn bei $x_i/n=3^l/y_i$ hat der Vorgänger $2x_i$ die Stufe $l+1$, der Vorgänger $(2x_i-1)/3$ die Stufe $l$. Im zweiten Fall ist der Phasenwert $1{,}5y_i/(1-1/(2x_i))$.
* Für $0{,}4\le y_i<1/2$ bilden wir ein Paar mit dem Vorgänger. Bei $y_i<0{,}4$ ist beim Vorgänger der Phasenwert kleiner als $0{,}601$, sodass wir eine Dreiergruppe bilden können. Jede vollständige Gruppe hat Mittelwert mindestens $1/2$, da $y_i>1/3$. Höchstens zwei Werte am Anfang bleiben übrig.

Also beträgt das Mittel von $n/x_i$ weniger als $2/(3\ln3)+2/30000-1/300+1/H<0{,}6036$. Auf einem Zyklus ist $\sum_i(1/T(x_i)-1/x_i)=0$. An ungeraden Eingaben gilt $1/T(x_i)<2/(3x_i)$, an geraden $1/T(x_i)=2/x_i$. Somit entfallen weniger als drei Viertel der Kehrwertsumme auf ungerade Eingaben. Für eine ganze Runde folgt $0<b\ln2-a\ln3<0{,}1509b/n$.

## 7. Reichweite und Prüfung

Die Zählung reiner Paritätswörter aus der vorherigen Notiz DN überschneidet sich mit [William C. Houze, Proposition 16](https://aixiv.online/pdf/2611.00363#page=16). Hier wird die Anzahl von Überschreitungen in jedem Fenster gewichtet. Eine Prioritätsbehauptung wird nicht erhoben.

Nach dem Entpacken startet `bash check.sh` mit Bash, Python 3.11 oder neuer ohne Optimierung und Lean 4.19.0 die Prüfung. Sie umfasst die Prüfsummen, die Hilfsbeweise, die Konstanten, kurze vollständige Worttests, die unabhängige Kontrolle der dreizehn Zahlenzeugnisse und deren Neuerzeugung. BoardDO.txt enthält die englischen Projektbeiträge.

**Die Collatz-Vermutung bleibt offen.** Häufige hohe Werte sind mit einer divergierenden Bahn vereinbar. Auch die Einschränkung für Zyklen lässt große Nenner zu. Die Gewichtung, die Logarithmenschranke und der Gesamtbeweis sind nicht vollständig in Lean formalisiert.
