# Wie lange kann eine Collatz-Bahn zwischen dem Startwert und seinem Fünffachen bleiben?

**Forschungsnotiz DM · 23. Dezember 2026**  
[Beiträge ab 3021857](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=3021723) · [Vorherige Notiz DL](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=3020745)

## Ergebnis und Reichweite

Sei $T(x)=x/2$ für gerade und $T(x)=(3x+1)/2$ für ungerade Zahlen. Schreibe $x_t=T^t(n)$. Für **jede ganze Zahl** $2^{71}\le n<2^{1024}$ gibt es einen Zeitpunkt

$$
0<t<\min\left(\frac78\sqrt n,\;64n^{11/25}\right)
\quad\text{mit}\quad x_t<n\quad\text{oder}\quad x_t\ge5n.
$$

Die Frist hängt allein von $n$ ab. Bei der gewöhnlichen Collatz-Abbildung genügen höchstens doppelt so viele Schritte. Der Beweis setzt weder das Ausbleiben von Wiederholungen noch frühere Bahnrekorde voraus. Insbesondere erreicht jeder mögliche Zyklus der verkürzten Abbildung mit Minimum in diesem Bereich mindestens das Fünffache seines Minimums.

Beispielsweise beträgt die in der Rechnung verwendete einheitliche Obergrenze für $2^{71}\le n<2^{72}$ genau 42 454 424 801 verkürzte Schritte. Die Aussage beruht auf einer endlichen Rechnung mit ganzen Zahlen und Brüchen über **953 Größenklassen**. Sie ist kein Nachweis der Konvergenz. Eine Bahn kann die obere Grenze überschreiten. Selbst ein späterer Abstieg unter einen höheren Neustartwert garantiert dann keinen Abstieg unter das ursprüngliche $n$.

## 1. Wie viele verschiedene Werte passen in den Bereich?

Fixiere $m$ mit $2^m\le n<2^{m+1}$. Wir betrachten Abschnitte aus $k$ Schritten, deren $k+1$ Werte sämtlich in $[n,5n)$ liegen. Setze $k=m-2$ für $71\le m\le100$ und $k=m+3$ für $101\le m\le1023$.

Beginnt der Abschnitt bei $x$, seien $d_j$ die Anzahl ungerader Eingaben in den ersten $j$ Schritten und $f_j=3^{d_j}/2^j$. Es gilt

$$
T^j(x)=xf_j\prod_{0\le i<j,\ T^i(x)\text{ ungerade}}
\left(1+\frac1{3T^i(x)}\right).
$$

Das Produkt ist mindestens 1 und höchstens $\exp(k/(3n))<g=1{,}000001$. Die letzte Ungleichung folgt aus $k/(3\cdot2^m)<1/1000001$ und $e^u\le 1/(1-u)$ für $0\le u<1$. Setze $C=5g$, $L=\min_{0\le j\le k} f_j$ und $U=\max_{0\le j\le k} f_j$. Dann muss

$$
\frac{n}{gL}\le x<\frac{5n}{U},\qquad U/L<C
$$

gelten. Das Paritätswort der Länge $k$ legt genau eine Restklasse modulo $2^k$ fest. Induktiv erhält Addition von $2^j$ die ersten $j$ Entscheidungen und ändert den dann erreichten Wert um $3^{d_j}$, also um eine ungerade Zahl. Die nächste Parität wird dadurch vertauscht.

**Die ersten 30 Klassen.** Das Intervall für $x$ ist $n(C/U-1/L)/g$ lang. Daher liefert ein Wort höchstens $\lceil8(C/U-1/L)\rceil$ verschiedene Starts, da $n/2^k<8$. Das erste Programm aktualisiert $d_j,L,U$ nach jeder der zwei möglichen Fortsetzungen. Es verwirft Wörter mit $U/L\ge C$. Das zweite Programm schneidet stattdessen schrittweise die Intervalle $[1/f_j,C/f_j)$ für $gx/n$.

**Die übrigen 923 Klassen.** Wegen $4n<2^k$ genügt eine Einheit pro zulässigem Wort. Alle Faktoren $f_j$ sind verschieden, da eine positive Zweierpotenz keine Dreierpotenz ist. Teile das Wort an seinem eindeutigen Minimum. Lies die Schritte vor dem Minimum rückwärts und verwende die Kehrwerte ihrer Faktoren. Auf beiden Seiten liegen dann alle nichtleeren Anfangsprodukte in $(1,C)$. Umgekehrt ergeben beliebige solche Teile ein zulässiges Wort mit genau diesem Minimum. Zähle für jede Länge beide Typen mit dem jeweiligen ungeraden Anteil als Zustand. Für jeden Trennpunkt multipliziere die beiden Anzahlen und summiere über die Trennpunkte. Die Gegenrechnung lässt sich auch als Zerlegung am Maximum lesen, bei der beide Seiten vertauscht sind.

Sei $V$ die Summe der so berechneten Beiträge und $N=V+k$. Unter $N+1$ aufeinanderfolgenden Werten im Bereich hätten die ersten $V+1$ jeweils noch $k$ Schritte im Bereich. Zwei müssten gleich sein. Es entstünde also ein vollständig im Bereich enthaltener Zyklus mit Länge höchstens $N$.

## 2. Warum keine Wiederholung möglich ist

Bei einer Runde aus $b$ Schritten mit $a$ ungeraden Eingaben ergibt das Produkt aus Abschnitt 1, jetzt über die ganze Runde,

$$
\alpha-\frac1{3\cdot2^m}<\frac ab<\alpha,\qquad \alpha=\log_3 2.
$$

Denn die Runde hat mindestens eine ungerade Eingabe und der Logarithmus der Korrektur ist höchstens $b/(3n)$. Außerdem gilt $\ln3>1$.

Jede Zeile von proof.txt enthält $m,k,N,p,q,r,s$. Die Prüfung weist mit positiven Nennern nach

$$
\frac pq<\alpha-\frac1{3\cdot2^m}<\alpha<\frac rs,
\qquad qr-ps=1,\qquad q+s>N .
$$

Jeder dazwischenliegende Bruch $a/b$ hat $b=s(aq-pb)+q(rb-as)\ge s+q>N$. Damit scheidet die Wiederholung aus. Der erste Austritt erfolgt spätestens bei $N$. Die beiden ausschließlich ganzzahligen Tests $64N^2<49\cdot2^m$ und $N^{25}<64^{25}2^{11m}$ geben die angegebenen Fristen.

Die Logarithmen werden mit der Reihe $2\sum_{j\ge0}z^{2j+1}/(2j+1)$ für $z=(x-1)/(x+1)$ und einem geometrischen Rest eingeschlossen. Die Erzeugung verwendet $\ln2,\ln3$, die Kontrolle verwendet $\ln2,\ln(3/2)$. Die Kontrolle prüft jede der Ungleichungen unabhängig davon, wie die Brüche gefunden wurden.

## 3. Korrektur der Einordnung von DL

Die Bedingung aus DL ist logisch hinreichend. Sie kann jedoch **vor einem Abstieg keinen zusätzlichen Fall erkennen**. Sei $n\ge2^{71}$, $H=\lfloor n/2048\rfloor$. Wenn bis zu einer Zeit $h\le H$ kein Abstieg erfolgt, gibt es unter $1\le t\le h$ weniger als $n/7\,100\,000$ Zeitpunkte mit $f_t\le4001/4000$, selbst wenn Wiederholungen mitgezählt werden. DL verlangt mindestens $\lceil n/6\,388\,000\rceil$ verschiedene Werte.

Zum Nachweis teilen wir die Zeitachse in vier Abschnitte $(j-1)n/8192<t\le jn/8192$. Wegen $3^{631}>2^{1000}$ gilt an gezählten Zeitpunkten $d_t\le\lceil631t/1000\rceil$, also $8192000d_t\le632jn$. Das Produkt aus Abschnitt 1 gibt bei ausbleibendem Abstieg $\ln f_t\ge-d_t/(3n)$. Somit liegt $d_t-\alpha t$ in einem Intervall der Länge höchstens

$$
\left(1/4000+632j/(3000\cdot8192)\right)/1{,}0986.
$$

Mit $p=190537$, $q=301994$ gilt $|q\alpha-p|<10^{-7}$. In jedem Block aus höchstens $q$ aufeinanderfolgenden Zeiten sind die ganzen Zahlen $qd_t-pt$ verschieden, da sie bereits modulo $q$ verschieden sind. Ihre Spannweite ist höchstens $q$ mal die obige Länge zuzüglich $q\cdot10^{-7}$. Das gibt in den vier Abschnitten höchstens 76, 83, 90 und 98 gezählte Zeiten pro Block. Mit höchstens $n/(8192q)+2$ Blöcken je Abschnitt folgt die Behauptung.

## 4. Eine zweite Alternative für beliebig große Starts

Seien $n\ge2^{71}$ und $H=\lfloor n/2048\rfloor$. Sind $x_0,\dots,x_H$ verschieden und alle mindestens $n$, dann sind **mehr als $H/1200$ davon mindestens $19n$**.

Wir zählen Fenster aus 70 Werten, die vollständig in $[n,19n)$ liegen. Setze $b=\lfloor\log_2 n\rfloor-71$, Maßeinheit $u=2^{65+b}$ und $j=\lfloor n/u\rfloor$. In diesen Einheiten genügt das größere Intervall $[X,Y)=[j,19(j+1))$ mit $64\le j\le127$. Teile es von links in Stücke $[A,B)$ der Länge 16 und gegebenenfalls ein kürzeres Reststück. Für jeden lokalen Präfixfaktor $f$ brauchen wir $Af<Y$ und $10^6Bf>999999X$. Das folgt wie in Abschnitt 1 aus der Produktdarstellung. Pro zulässigem Paritätswort der Länge 69 gibt es in diesem Stück maximal $2^b$ Starts.

Für jedes $j$ prüfen zwei Zählungen, dass die Summe der zulässigen Wortzahlen über die Stücke, multipliziert mit $2^b$, kleiner als $47n/(50\cdot2048)$ ist. Wegen der Verschiedenheit lässt sich jeder solche Start nur einmal verwenden. Unter den $H-68$ Fenstern berührt jeder hohe Wert höchstens 70. Für die Anzahl $s$ der hohen Werte gilt daher $H-68<47n/(50\cdot2048)+70s$. Umstellen liefert $1200s>H$.

## 5. Prüfstatus und Reproduktion

Mit Python 3.11 oder neuer ohne Optimierung, Bash und Lean 4.19.0 genügt nach dem Entpacken `bash check.sh`. Die Datei proof.txt enthält alle 953 Zahlenzeugnisse. verify.py prüft sie einschließlich beider Fristen. Die ersten Vergleichsläufe zeigten, dass die einfache Zählung für zwei Klassen zu grob war. Die Intervallrechnung bis einschließlich $m=100$ schließt beide ein. Für die endgültige Prüfung verwenden Erzeugung und Kontrolle dort einheitlich $k=m-2$.

DM.lean und Farey.lean enthalten Hilfsbeweise, unter anderem für die Verschiedenheit der Rotationswerte und die Nennerabschätzung. Die vollständige kombinatorische Herleitung und die Tabellen sind nicht in Lean formalisiert. BoardDM.txt enthält die englischen Projektbeiträge. Es gibt keinen vollständigen Beweis der Collatz-Vermutung.
