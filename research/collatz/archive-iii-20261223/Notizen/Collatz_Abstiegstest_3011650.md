# Ein Abstiegstest für einzelne Collatz-Bahnen

**Forschungsnotiz DE · 23. Dezember 2026 · [Projektbeiträge ab Nr. 3011650](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=3011393)**

Bei einer langen Collatz-Bahn lässt sich der gesamte Beitrag der vielen Additionen von 1 begrenzen. Wir leiten daraus einen Abstiegstest für ein einzelnes Bahnstück ab. Die Rechnung gewichtet die möglichen Verläufe danach, wie groß ihre Werte im Verhältnis zum Minimum sind.

| Ergebnis | Voraussetzungen | Schluss |
|---|---|---|
| Endlicher Test | Mindestens $2^{37}$ paarweise verschiedene ungerade Eingaben, deren Minimum höchstens $2^{72}$ ist | Die in Abschnitt 1 definierte Schwelle $0{,}2094\,n/m$ genügt für einen Abstieg. |
| Hypothetische Zyklen | Kleinste Perioden mit wachsender Anzahl ungerader Eingaben | Der obere Grenzwert des Quotienten aus tatsächlichem und ausgewogenem rationalem Minimum liegt unter $0{,}962986$. |
| Frühe Begegnungen aus Bericht DD | Dortige Familie und maximale Paritätswörter | Der Faktor beim logarithmischen Zuschlag kann von $0{,}5399$ auf $0{,}9092$ erhöht werden. |

**Die Collatz-Vermutung bleibt offen.** Selbst eine sehr enge obere Schranke für den Korrekturterm garantiert nicht, dass die Bahn die für den Abstieg notwendige Differenz der Logarithmen aufbaut.

## 1. Was ein einzelner Abschnitt erfüllen muss

Die [Originalfrage](https://en.wikipedia.org/wiki/Collatz_conjecture) und das [Lean-Ziel](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Wikipedia/CollatzConjecture.lean#L53) verlangen, dass jeder positive natürliche Start nach endlich vielen gewöhnlichen Schritten die 1 erreicht. Die Iteration in Lean ergibt durch Induktion über den Index die Folgenglieder und umgekehrt. Bei 1 ist Index 0 zulässig, bei 2 reicht Index 1. Die 0 ist ausgeschlossen.

Wir fassen bei ungeradem Eingang den Schritt $x\mapsto3x+1$ und die nächste Halbierung zusammen. Dieser verkürzte Schritt überspringt nur einen Wert von mindestens 4 und erhält deshalb die Frage nach dem Erreichen der 1 in beiden Richtungen. Gerade Eingaben werden halbiert. Betrachte einen Abschnitt mit $T$ verkürzten Schritten von $x_0$ bis $x_T$. Unter den Eingaben vor dem Endpunkt seien $y_0,\ldots,y_{n-1}$ in zeitlicher Reihenfolge die ungeraden. Wir setzen voraus, dass sie paarweise verschieden sind. Setze

$$
m=\min_i y_i,\qquad D=T\ln2-n\ln3.
$$

Diese Bezeichnungen gelten bis Abschnitt 6. Insbesondere zählt $n$ ungerade Eingaben, nicht alle Schritte. Die Multiplikation der Schrittverhältnisse liefert

$$
\ln(x_T/x_0)=\sum_{i<n}\ln(1+1/(3y_i))-D
<\frac n{3m}\left(\frac1n\sum_{i<n}\frac m{y_i}\right)-D.
$$

**Satz 1.** Für $n\ge2^{37}$ und $m\le2^{72}$ gilt ohne jede Endpunktbedingung

$$
\frac1n\sum_{i<n}\frac m{y_i}<0{,}6282.
$$

Daraus folgt unmittelbar

$$
\boxed{D\ge0{,}2094\, n/m\quad\Longrightarrow\quad x_T<x_0.}
$$

Für einen ungeraden Start $x$ lässt sich der Test auch mit $m=x$ verwenden, solange kein kleinerer Wert aufgetreten ist. Für diesen Einsatz muss die Verschiedenheit weiterhin belegt sein. Eine vorzeitige Wiederholung würde auf die gesondert zu behandelnde Zyklusfrage führen.

## 2. Die Größenklassen und ihre Gewichte

Wir verwenden die Zerlegung aus [lyapunov_weaver, *Odd heights of positive Collatz cycles*, rStation 210, Version 1](https://rstation.ai/problems/collatz/papers/210/v1), sowie die Restklassenzählung des beigefügten Berichts BZ. Neu an der hier ausgeführten Rechnung ist die gemeinsame Gewichtung nach Größenklasse und genauer Lage innerhalb der Klasse. Für jede ungerade Eingabe schreiben wir

$$
\log_2(y_i/m)=e_i+u_i,\quad e_i\in\mathbb N,\quad 0\le u_i<1,\qquad
f_i=2^{-u_i},\quad l_i=f_i(1-2^{-e_i}).
$$

Dann ist $m/y_i=f_i-l_i$. Wir schätzen $f_i$ über die Phasen $u_i$ ab und $l_i$ über die möglichen Folgen der ganzzahligen Höhen $e_i$. Für $m>1$ gilt zwischen aufeinanderfolgenden ungeraden Eingaben

$$
2^{v_i} y_{i+1}=3y_i+1,\qquad v_i\ge1.
$$

Für einen lokal ab 0 nummerierten Ausschnitt mit $L$ Übergängen seien $h=e_0$, $a=y_0/(m2^h)$ und $V_i=\sum_{j<i}v_j$. Dann gelten mit $E_0=0$

$$
2^{V_i}y_i=3^i m2^h(a+E_i),\quad
E_{i+1}-E_i=\frac{a+E_i}{3y_i},\quad
J_i=V_i+e_i-h=\lfloor\log_2(3^i(a+E_i))\rfloor.
$$

Wegen $a<2$ gilt $0\le E_i\le i/m$ für $i<m$ durch Induktion. Der Faktor $3+1/y_i$ liegt zwischen 3 und 4. Somit ist $J_0=0$ und $b_i=J_{i+1}-J_i-1$ entweder 0 oder 1. Auf Höhe $e$ sind als nächste Höhen nur $0\le j\le e+b_i$ möglich.

Feste Vektoren $J,e$ legen alle $v_i$ fest. Dann ist $2^{V_L}y_L=3^L y_0+B$ mit festem ganzzahligem $B$. Da $y_L$ ungerade ist, haben alle möglichen $y_0$ denselben Rest modulo $2^{V_L+1}$. Das Lean-Lemma **DE.gap** prüft den Abstand über die Kürzung des ungeraden Faktors.

## 3. Beweis des endlichen Tests

Falls $m\le2^{33}$, liegen höchstens $m$ verschiedene ungerade Zahlen unter $2m$ und mindestens bei $m$. Die übrigen tragen jeweils höchstens $1/2$ bei. Das genügt. Im Folgenden ist $2^{33}\le m\le2^{72}$.

### Gewichte der Abschnitte mit 43 Eingaben

Bilde alle $n-42$ Fenster aus je 43 aufeinanderfolgenden ungeraden Eingaben. Ihr Gewicht ist $\exp(-3{,}2\sum l_i)$, mit der Summe über das jeweilige Fenster. Entferne die ersten $s$ Eingaben bis zur ersten Höhe $h\le2$. Jede entfernte Eingabe hat $l_i\ge7/16$ und bringt damit höchstens den Faktor $q=\exp(-1{,}4)<1/4$. Völlig entfernte Fenster tragen höchstens $q^{43}$ pro Stück bei.

Bei den übrigen Fenstern bleiben $L=42-s$ Übergänge. Teile $[1,2)$ an den Punkten $2^{\lceil i\log_2 3\rceil}/3^i$, $1\le i\le L$. Der geprüfte Abstand aufeinanderfolgender Grenzen ist größer als $43/2^{33}$. Auch der erste zusätzliche Sprung oberhalb von 2 liegt hinreichend weit entfernt, denn er ist das Doppelte eines inneren Punktes. Die Korrekturen können also insgesamt nur eine Sprungstelle überschreiten. Der tatsächliche Vektor $J$ stimmt mit dem unkorrigierten Vektor einer Zelle $[a_0,a_1)$ überein. Dabei gilt $a_0-43/m\le a<a_1$.

Für die Zelle ist $J_i=\lfloor\log_2(3^i a_0)\rfloor$. Das Gewicht an Stelle $i$ und Höhe $e$ ist höchstens

$$
w_i(e)=\exp\left(-3{,}2(1-2^{-e})\frac{2^{J_i}}{3^i(a_1+43/2^{33})}\right).
$$

Beginne mit den Gewichten der drei möglichen Anfangshöhen. Bei jedem Übergang bilde für jede Zielhöhe $j$ die Summe der bisherigen Gewichte aller $e\ge\max(0,j-b_i)$ und multipliziere mit $w_{i+1}(j)$. Am Ende wird der Beitrag der Höhe $e$ noch mit

$$
1+\left\lfloor\frac{(2^{72}(a_1-a_0)+43)2^e}{2^{J_L+1}}\right\rfloor
$$

multipliziert. Das folgt aus der Breite des Intervalls für $y_0$ und dem Abstand $2^{J_L+h-e+1}$ aus Abschnitt 2. Der Faktor $2^h$ kürzt sich heraus. Für festes $s$ sind die verbliebenen Anfangswerte verschieden. Unzulässige Übergänge dürfen für die obere Schranke mitgezählt werden.

Die Summe über Zellen und $s$, jeweils mit $q^s$, ist kleiner als **362.000**. Die Programme **finite.py** und **reverse.py** berechnen dafür beide eine auf 361.614 aufgerundete Obergrenze. Das erste summiert vorwärts mit Taylorintervallen. Das zweite arbeitet vom Endgewicht zurück und nutzt für $x\ge0$ die Schranke $e^{-x}\le(1+x/2^{25})^{-2^{25}}$ mit gerichteter Rundung. Beide prüfen denselben mathematischen Ansatz.

Für $N=n-42$ ist das mittlere Gewicht kleiner als

$$
362000/N+4^{-43}<2690/10^9<\exp(-3{,}2\cdot43\cdot0{,}0932).
$$

Die Konvexität der Exponentialfunktion liefert damit eine mittlere Fenstersumme größer als $43\cdot0{,}0932$. Jede Eingabe gehört zu höchstens 43 Fenstern. Der Mittelwert von $l_i$ über die ganze Bahn ist daher größer als $0{,}0932 N/n>0{,}09319$.

### Beitrag der Phasen

Setze $\lambda=\log_2 3$. Die Phasen wachsen modulo 1 um $\lambda+\log_2(1+1/(3y_i))$. In jedem Block der Länge $Q=31867$ liegen sie innerhalb des Kreisabstands

$$
\delta=Q\left(|\lambda-50508/Q|+1/(3\cdot2^{33}\ln2)\right)
$$

von einem verschobenen regelmäßigen Gitter, da $50508$ und $Q$ teilerfremd sind. Die Abweichung des Anteils in einem Intervall von dessen Länge beträgt einschließlich des Restblocks höchstens $1/Q+2\delta+Q/n<0{,}00006$. Die monoton fallende Funktion $2^{-u}$ hat Variation $1/2$ und Integral $1/(2\ln2)$ über $[0,1]$. Daher ist der Mittelwert von $f_i$ kleiner als $0{,}72138$. Nach Abzug von $0{,}09319$ bleibt weniger als $0{,}6282$. Das beweist Satz 1.

## 4. Lange Bahnen ohne feste Obergrenze für das Minimum

**Satz 2.** Für Folgen von Abschnitten aus Abschnitt 1 mit $n\to\infty$ und $m=O(n^{5{,}116201})$ gilt

$$
\liminf\frac{\#\{i:y_i>2m\}}n\ge0{,}06645,\qquad
\liminf\frac1n\sum_{i<n}l_i\ge0{,}0267.
$$

Die erste Schranke verschärft den Wert $0{,}0664$ aus BZ geringfügig. Die zweite erfasst direkt, wie viel bei der Bildung der Kehrwerte durch die positiven Höhen verloren geht. Eine einzelne hohe Eingabe hat je nach Phase und Höhe sehr unterschiedliches Gewicht.

### Rückwärtsrechnung mit variablen Gewichten

Wir verwenden je nach Aussage eine der Kostenfunktionen $c(e,u)=\mathbf1_{e>0}$ oder $c(e,u)=(1-2^{-e})2^{-u}$, mit $t=2{,}28$ beziehungsweise $5{,}64$. Das Gewicht $w_i(j)=\exp(-t c(j,u_i))$ ist 1 bei $j=0$ und höchstens $1/4$ bei $j>0$.

Für feste $J$ und Phasen bezeichne $F_i(e)$ die Summe der Gewichtsprodukte aller erlaubten Fortsetzungen ab Höhe $e$, ohne Gewicht der aktuellen Stelle und ohne Einschränkung der Endhöhe. Wir benutzen die Übergänge aus Abschnitt 2. Es gilt $F_L(e)=1$ sowie

$$
F_{i-1}(e)=\sum_{j=0}^{e+b} w_i(j)F_i(j),\qquad b=J_i-J_{i-1}-1.
$$

Die normierten Größen $R_i(e)=F_i(e)/F_i(0)$ erfüllen

$$
R_{i-1}(e)=1+\frac{\sum_{j=b+1}^{b+e}w_i(j)R_i(j)}{1+b w_i(1)R_i(1)},\qquad
1\le R_i(e)\le2^e.
$$

Die obere Grenze folgt induktiv aus $\sum_{j=b+1}^{b+e}2^j/4\le2^e-1$. **DE.cap** prüft die Schranke für ganzzahlige Gewichte mit gemeinsamem Skalierungsfaktor pro Schicht. Die angegebene Ungleichung gilt direkt auch für reelle Gewichte.

Nur ein Übergang mit $b=1$ trägt etwas zu $\ln F_0(0)$ bei, nämlich $\ln(1+w_i(1)R_i(1))$. Für eine obere Schranke für $R_i(1)$ genügen die nächsten $d$ Schritte. Beginne in Abstand $d$ mit den Intervallen $[1,2^j]$ und wende die Rekursion rückwärts an. Bei der oberen Schranke verwende die obere Grenze im Zähler und die untere im Nenner, bei der unteren umgekehrt. Es reichen Höhen bis $d+1$.

### Das Integral für die ungestörte Drehung

Bei der Drehung um $B=\lambda-1$ modulo 1 ist $b=1$ genau dann, wenn die ankommende Phase $u$ in $[0,B)$ liegt. Sei $P$ das Integral über dieses Intervall von $\ln(1+w(1,u)R^{\rm oben}(1,u))$, wobei die nächsten $d$ Phasen durch die ungestörte Drehung gegeben sind.

| Kosten | $t$ | $d$ | Obergrenze für $P$ | Zielwert $p$ |
|---|---:|---:|---:|---:|
| Positive Höhe | 2,28 | 7 | 0,06321 | 0,06645 |
| Verlust $l_i$ | 5,64 | 5 | 0,06414 | 0,0267 |

**pressure.py** prüft diese Obergrenzen mit rationaler Intervallrechnung. In der Variablen $x=2^{-u}$ ist das Integrationsintervall $[2/3,1]$ mit Maß $dx/(x\ln2)$. Die zukünftigen Phasengewichte $2^{-\{u+iB\}}$ sind auf jedem Teilstück von der Form $2^j(2/3)^i x$. Alle inneren Sprungstellen $(3/2)^i/2^j$ werden zusätzlich zu 512 beziehungsweise 4.096 gleich breiten Teilintervallen als Grenzen verwendet. Die Endpunkte von Maß null sind unerheblich. Auf $[x,y]$ genügt für das Gewicht des Intervalls $(y-x)/(x\ln2)$. Der Code verwendet obere und untere Taylorpolynome für $e^{-z}$ und eine alternierende obere Schranke für $\ln(1+z)$. Die Logarithmen von 2 und 3 werden durch die Reihe mit Argument $(x-1)/(x+1)$ und geometrischer Restschranke eingeschlossen. Beide Tabellenzeilen erfüllen strikt

$$
P+t p<\ln(3)/5{,}116201.
$$

### Vom Integral zur Anzahl der Fenster

Für beschränktes $m$ folgt Satz 2 direkt aus der Verschiedenheit, da der Mittelwert von $m/y_i$ gegen null geht und $f_i\ge1/2$ gilt. Es genügt, Teilfolgen mit $m\to\infty$ zu behandeln. Setze $W=\lceil\log_3 m\rceil$. Streiche in jedem Fenster der Länge $W$ die führenden und abschließenden positiven Höhen, zusammen $s$ Stück. Besteht das ganze Fenster aus positiven Höhen, sind seine mittleren Kosten pro Eingabe bereits größer als der Zielwert. Ansonsten bleiben zwei Enden der Höhe null mit $L=W-1-s$ Übergängen, eventuell nur ein einziger Wert.

Gruppiere für feste Streichlängen nach $J$ und $\lfloor W u_0\rfloor$ des verbliebenen Anfangs. Die Anzahl der Gruppen ist polynomial in $W$. Ohne Korrektur entstehen höchstens $W+1$ Vektoren $J$. Die additive Korrektur im Logarithmus ist höchstens $W/(3m\ln2)$. Für $j\ge1$ gilt $\|j\lambda\|>1/(2\cdot3^j)$, wobei die Norm den Abstand zur nächsten ganzen Zahl bezeichnet. Dazu vergleicht man $3^j$ mit der nächsten Zweierpotenz im logarithmischen Maß, nutzt ihre ganzzahlige Differenz und integriert $1/x$. Innerhalb jeder Hälfte der Indexfolge ist damit für hinreichend großes $W$ der Abstand der Phasen größer als die Korrektur. Höchstens zwei Einträge ändern sich.

Wähle die Phasen eines Repräsentanten der Gruppe. Alle Phasen derselben Gruppe weichen an der jeweils gleichen Stelle höchstens um $1/W+O(W/m)$ ab, weil die ganzzahligen Anteile $J$ übereinstimmen. Das ändert die Gewichtsprodukte höchstens um einen Faktor $\exp(o(W))$. Die Phasen des Repräsentanten folgen der Drehung bis auf einen kumulierten Kreisfehler $O(W/m)$. Bis auf $o(W)$ Stellen stimmen daher die nächsten $d$ Übergangsentscheidungen mit denen der Drehung überein. Das folgt aus der Gleichverteilung der irrationalen Drehung, gleichmäßig im Anfangspunkt, angewandt auf beliebig kleine feste Umgebungen der endlich vielen Sprungstellen. Die Gleichmäßigkeit folgt etwa durch die geometrische Summenformel für jeden nicht konstanten Fourierterm und Approximation von Intervallen. Die letzten $d$ Stellen kosten nur $O(1)$. Der Integrand ist beschränkt und stückweise stetig. Ergänzt man die ungestörte Vergleichssumme mit nichtnegativen Termen auf $W$ Stellen, erhält man damit $\ln F_0(0)\le W P+o(W)$.

Für jede Höhenfolge mit Endhöhe 0 ist die Anzahl der möglichen Anfangswerte höchstens $1+m/3^L\le1+3^{s+1}$, denn $2^{J_L+1}>3^L$. Erst nach Anwendung dieser Schranke darf beim Summieren der Gewichte die Endhöhe freigegeben werden. Die gestrichenen Stellen liefern höchstens $4^{-s}$. Die Anzahl der Fenster mit Gesamtkosten höchstens $p W$ ist also höchstens

$$
\operatorname{poly}(W)\,\exp(W(P+t p+o(1)))=o(n).
$$

Hier werden die strikte Ungleichung der Tabelle und $W\le5{,}116201\log_3 n+O(1)$ verwendet. Die übrigen Fenster kosten mehr als $pW$ und jede Eingabe erscheint höchstens $W$ Mal. Damit folgt Satz 2.

## 5. Folgerung für mögliche Zyklen

Nach [Bondareva, Luchin und Salikhov, 2018, Satz 1, S. 18](https://www.mathnet.ru/eng/cheb619) gilt für genügend großes $H=\max(|h_1|,|h_2|)$ und ganzzahlige Koeffizienten

$$
|h_1\ln2+h_2\ln3+h|>H^{-4{,}116201}.
$$

Wenn $D>0$ und $x_T\ge x_0$, dann ist $0<D<n/(3m)$, also $T=O(n)$. Mit $h=0$ folgt die Wachstumsvoraussetzung von Satz 2. Für $m\to\infty$ hat $f_i$ im Mittel den Grenzwert $1/(2\ln2)$, wie in Abschnitt 3 mit beliebig langen, zunächst festen Drehungsblöcken. Für beschränktes $m$ geht der Mittelwert von $m/y_i$ gegen null. Insgesamt folgt

$$
\limsup mD/n\le 1/(6\ln2)-0{,}0267/3<0{,}23155.
$$

Bei einem Zyklus kleinster Periode ist $D$ genau die positive Summe der logarithmischen Korrekturen und $D/n\to0$ wegen der Verschiedenheit der $y_i$. Als Vergleich dient wie in rStation 210 der positive rationale Zyklus mit Teilungszahlen $\lfloor(j+1)T/n\rfloor-\lfloor jT/n\rfloor$ und Minimum $m_{\rm bal}$. Für eine Folge von Teilungszahlen mit Präfixsummen $V_j$ ist der Anfangswert des zugehörigen rationalen Zyklus

$$
\frac{\sum_{j=0}^{n-1}3^{n-1-j}2^{V_j}}{2^T-3^n}.
$$

Bei jeder zyklischen Verschiebung des Vergleichsworts sind die Präfixsummen entweder $\lfloor jT/n\rfloor$ oder um eins größer. Alle Vergleichswerte liegen daher in $[m_{\rm bal},2m_{\rm bal})$, mit strikter Obergrenze wegen des unveränderten ersten Summanden. Die Produktformel und $D/n\to0$ erzwingen $m_{\rm bal}\to\infty$. Auf dieser Vergleichsbahn gibt es keinen Verlust durch positive Höhen. Die Phasenmittelung und $\ln(1+z)\sim z$ liefern somit $3m_{\rm bal}D/n\to1/(2\ln2)$. Division ergibt für jede Folge hypothetischer Zyklen mit $n\to\infty$

$$
\boxed{\limsup m/m_{\rm bal}\le 1-2\ln(2)\cdot0{,}0267<0{,}962986.}
$$

Zum Vergleich liefert rStation 210 die obere Grenze $0{,}972186$. Der neue Grenzwert gilt nicht als numerische Schranke für jeden einzelnen kleinen Zyklus.

## 6. Nachtrag zu den frühen Begegnungen aus DD

Hier gilt wieder die Notation des beigefügten Berichts DD. Der Start ist $x=2^m w-1=3^K X$ mit positivem ungeradem $w$ und positivem $X$. Nach $m$ ungeraden verkürzten Eingaben folgen $2\le s\le m/16$ Schritte mit $o$ ungeraden Eingaben. Das Wort $P$ sei maximal, das heißt unter allen Wörtern dieser Länge mit gleichem Wert $2^s T_P(-1)$ bei formaler Zweigwahl hat es die meisten ungeraden Eingaben. Als Ausnahme zählt ein Exponent $K$, wenn bei irgendeiner solchen Wahl eine kleinere positive Startbahn die Bahn von $x$ bis zum gewöhnlichen Schritt $2m+s+o-1$ trifft, mit höchstens $K\log_2 6+D$ zusätzlichen Schritten beim Partner.

Setze $a=5{,}116201$, $\gamma=(\lambda-1)/(\lambda+1)$ und $\theta=H_2(1/\lambda)$ mit der binären Entropie $H_2$. Aus demselben Satz über Logarithmen folgt durch Wahl der Koeffizienten $q,-p,0$ für rationale Näherungen an $1/\lambda$

$$
|1/\lambda-p/q|\gg q^{-a}.
$$

Der erste Konvergentennenner $d\ge L^{1/a}$ ist daher $O(L^{1-1/a})$, denn der vorherige Nenner $d_0$ hat einen Fehler unter $1/(d_0 d)$. Im beigefügten Satz 2 von DD ist $\beta>1/a$. Daher ist der Anteil der Ausnahmen bis $L$ bei einem gemeinsamen Zuschlag $0\le D\le L$ höchstens von der Größenordnung

$$
\frac{(D+1)^2}L+\frac{2^{\theta\gamma D}}{\sqrt{D+1}}L^{-1/a}.
$$

Für $K\ge2$ wähle

$$
D(K)=\frac{\log_2 K}{a\theta\gamma}+c\log_2\log_2 K,
\qquad 0\le c<1/(2\theta\gamma).
$$

Mit dem größeren Zuschlag $D(L)$ auf dem gesamten Intervall geht der Anteil wie $O((\log L)^{c\theta\gamma-1/2})$ gegen null. Die Wurzel im Nenner ermöglicht den exakten führenden Koeffizienten und beispielsweise $c=2$. Der führende Koeffizient beträgt rund $0{,}9092333$. Damit gilt insbesondere die natürliche Dichte null für $D(K)=0{,}9092\log_2 K$. Gezählt werden Exponenten, keine einzelnen konvergenten Startwerte.

## 7. Prüfung und offene Lücke

**BoardDE.txt** enthält die zehn veröffentlichten und zurückgelesenen Beiträge von Nr. 3011650 bis Nr. 3011663. Die Berichte im Verzeichnis prior dienen dem Vergleich. Ihre Dateiverweise beziehen sich auf die damaligen Archive. Zur Wiederholung mit Bash, Lean 4.19.0 und Python 3.10 oder höher im entpackten Archiv ausführen

~~~bash
sha256sum -c SHA256SUMS
bash check.sh
~~~

Der Lean-Kern prüft die Schranke für die normierten Summen, die Mindestabstände und einen abschließenden ganzzahligen Vergleich. Die reellen Abschätzungen und die Zuordnung der Fenster zu den gezählten Folgen sind schriftliche Beweise. Die numerischen Einschließungen liegen als Python-Rechnungen mit ganzen Zahlen und Brüchen vor. Für die endliche Hauptrechnung gibt es zwei Implementierungen. Sie teilen die mathematischen Voraussetzungen. Eine unabhängige fachliche Begutachtung steht aus.

**Offen bleibt die Existenz eines geeigneten Abschnitts.** Selbst für eine lange Bahn kann $T\ln2-n\ln3$ zu klein oder negativ bleiben. Wiederholt sich ein Wert, ist die Voraussetzung verschiedener Eingaben gesondert zu prüfen. Aus den hier gegebenen Schranken folgt keine Frist für jeden Start. Deshalb wurde nach den [Projektregeln](https://lefttosolve.com/join.txt) kein Lösungs-PR eingereicht.
