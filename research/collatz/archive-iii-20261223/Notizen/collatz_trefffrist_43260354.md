# Lange Wartezeiten bei langsam wachsender Höhe

Forschungsnotiz vom 15. Dezember 2026. Computerunterstützter Beweis mit ganzzahligem Prüfcode. Keine Lean-Verifikation und kein Anspruch auf Priorität.

## Ergebnis

Sei $C$ der gewöhnliche Collatz-Schritt. Gerade Zahlen werden halbiert, ungerade auf $3x+1$ abgebildet. Der verkürzte Schritt $T$ schließt bei ungeradem Eingang die anschließende Halbierung ein. Für $n>1$ setzen wir

$$
H(n)=\min\{\max(i,j):1\le m<n,\ i,j\ge0,\ C^i(n)=C^j(m)\},\qquad
D(n)=\min\{i\ge1:C^i(n)<n\}.
$$

Leere Minima bedeuten unendlich. Es laufen zwei getrennte Uhren, und beide werden durch dieselbe Frist beschränkt. Ein kleinerer Start, der erst nach der Frist eine frühe Stelle der Bahn besucht, ist für die untere Schranke unerheblich.

**Satz.** Zu jedem positiven ganzen $M$ gibt es eine explizite unendliche arithmetische Progression von Startwerten. Mit $h=1719M$ und $\ell=\lceil M/15878\rceil$ gilt auf ihr

$$
h\le H(n)\le D(n)\le h+\ell,\qquad
n\le C^i(n)<6n\,2^{h/27294282}\quad(0\le i\le h).
$$

Die obere Höhengrenze verdoppelt sich pro 27 294 282 gewöhnlichen Schritten. Der Faktor hängt von der gewählten Frist ab. Das Ergebnis lässt offen, ob beliebig lange Wartezeiten auch mit einer festen Schranke wie $6n$ möglich sind.

**Exaktes Beispiel.** Für $M=25166$ gilt auf der gesamten zugehörigen Progression

$$
H(n)=43\,260\,354,\qquad D(n)=43\,260\,356.
$$

Zum Zeitpunkt $H(n)$ erreicht die Bahn eine Zahl $y$ mit $2n<y<3n$. Der kleinere Start $(y-1)/3$ erreicht $y$ in genau einem Schritt. Das ist ein Beispiel, bei dem der Vergleich mit kleineren Bahnen vor dem ersten Abstieg greift.

## 1. Das sich wiederholende Paritätswort

Setze $L=1054$, $N=665$, $A=3^N$, $B=2^L$ und $r=A/B>1$. Die ungeraden Eingänge der verkürzten Bahn stehen an den nullbasierten Positionen
$$
a_i=\lfloor iL/N\rfloor,\quad 0\le i<MN.
$$
Alle übrigen Eingänge vor $ML$ sind gerade. Die Abstände zwischen ungeraden Eingängen sind 1 oder 2. Die Folge wiederholt sich nach $L$ verkürzten beziehungsweise $L+N=1719$ gewöhnlichen Schritten. Die Wiederholung betrifft die Paritäten, nicht die Zahlenwerte.

Für die Phase $b=iL\bmod N$ ist der nächste Abstand $v=\lfloor(b+L)/N\rfloor$ und die nächste Phase $b'=b+L-vN$. Ab dieser Phase definieren wir
$$
S_b=\sum_{j\ge0}\frac{2^{\lfloor(jL+b)/N\rfloor}}{3^{j+1}}.
$$
Die Summe konvergiert, da sich der Summand nach $N$ Stellen mit $B/A<1$ multipliziert. Es gilt $S_{b'}=(3S_b-1)/2^v$. Die Summen sind monoton in $b$. Die exakte Rechnung ergibt
$$
\lfloor S_0\rfloor=3664765,\qquad \lfloor S_{N-1}\rfloor=7321894.
$$

Für ein endliches Paritätswort der Länge $j$ mit $p$ ungeraden Eingängen an Positionen $b_0,\ldots,b_{p-1}$ gilt durch Iteration
$$
T^j(x)=\frac{3^p}{2^j}\left(x+\sum_{i=0}^{p-1}\frac{2^{b_i}}{3^{i+1}}\right).
$$
Die Summe in der Klammer nennen wir im Folgenden die normierte Konstante. Für ein endliches Stück der Referenzfolge, das in Phase $b$ beginnt, ist sie kleiner als $S_b$.

## 2. Progression und Höhenschranke

Schreibe $Q=\lfloor h/2\rfloor$ und
$$
U=\sum_{i=0}^{N-1}2^{a_i}3^{N-1-i},\quad
S_0=U/(A-B),\quad
U_M=U(A^M-B^M)/(A-B).
$$
Wähle alle $n\ge2^{80}$ mit
$$
n\equiv0\pmod{3^Q},\qquad A^M n+U_M\equiv0\pmod{2^{LM+\ell}}.
$$
Es gibt genau eine Restklasse modulo $3^Q2^{LM+\ell}$. Die zweite Bedingung erzwingt das beschriebene Paritätswort und danach $\ell$ Halbierungen. Denn Ganzzahligkeit des vorgegebenen affinen Endwerts erzwingt modulo 2 das erste Bit, und nach Ausführung des ersten Schritts folgt die Behauptung induktiv. Der Wert nach $h$ gewöhnlichen Schritten ist
$$
y=T^{LM}(n)=r^M(n+S_0)-S_0.
$$

Nach $t\le ML$ verkürzten Schritten ist die Anzahl ungerader Eingänge $\lceil tN/L\rceil$. Der Multiplikator liegt daher zwischen 1 und $3r^M$ mit strikter oberer Grenze. Damit bleiben alle verkürzten Werte ab $n$ und unter $3r^M(n+S_0)$. Ein ausgelassener gewöhnlicher Zwischenwert ist doppelt so groß wie der anschließende verkürzte Wert.

Der Code prüft durch Potenzvergleich $[r(1+2^{-40})]^{15878}<2$. Wegen $S_0/n<2^{-40}$ folgt $r^M(n+S_0)<n2^{M/15878}$. Dies ergibt die Höhenschranke und $y/2^\ell<n$. Insbesondere ist $D(n)>h$ und $D(n)\le h+\ell$.

## 3. Worum es beim Ausschluss früherer Treffen geht

Wir zeigen für **jeden** verkürzten Endpunkt bis einschließlich $T^{LM}(n)$, dass kein positiver Start unter $n$ ihn mit höchstens $Q$ ungeraden verkürzten Eingängen erreicht. Die Zahl der Halbierungen des Besuchers ist dabei frei.

Angenommen, ein Treffen geschieht bei zwei gewöhnlichen Uhren kleiner als $h$. Falls eine Seite gerade in einem ausgelassenen Zwischenwert steht, gehen beide noch einen Schritt. Da der Wert gerade ist, sind beide anschließend verkürzte Endpunkte. Beide Uhren sind nun höchstens $h$, also hatte der Besucher höchstens $Q$ ungerade Eingänge. Der genannte Ausschluss genügt deshalb für $H(n)\ge h$.

Beim Rückwärtsvergleich können führende Halbierungen vor dem ersten ungeraden Besuchereingang gestrichen werden. Der dann verbleibende Besucherstart ist höchstens so groß wie zuvor. Rein gerade Besucher können einen Wert ab $n$ nicht von unten erreichen. Das Ziel $n$ selbst hat wegen $3\mid n$ keinen Rückweg mit einem ungeraden Eingang, denn auch alle Verdopplungen von $n$ sind durch 3 teilbar.

## 4. Rückwärtsvergleich und endlicher Fortsetzungstest

Fixiere nun einen Zielwert mit $p\ge1$ ungeraden Eingängen auf dem Referenzweg und $q\ge1$ auf dem Besucherweg. Gehe auf beiden Seiten gleichzeitig jeweils bis zum vorherigen ungeraden Eingang zurück. Ein solcher Schritt hat die Form $(2^g z-1)/3$ für $g\ge1$. Auf Referenzseite ist die Länge $v$ stets 1 oder 2, beim ersten Rückweg möglicherweise durch den Zielzeitpunkt verkürzt.

Vergleiche die aktuellen Werte $X$ der Referenz und $Y$ des Besuchers. Sei $d$ die bisherige Länge des Rückwegs beim Besucher abzüglich der Länge bei der Referenz. Solange diese Differenz an allen bisher verglichenen Stellen nichtnegativ ist, gilt
$$
Y=2^d X+e,\quad e\in\mathbb Z_{\ge0}.
$$
Am Ziel beginnen wir mit $d=e=0$. Beim nächsten Rückweg gilt
$$
d'=d+g-v,\qquad e'=(2^g e+2^{d'}-1)/3,
$$
was bei $d'\ge0$ die Behauptung erhält.

Für eine solche Stelle vor dem Ziel, an der noch mindestens ein ungerader Eingang bis zum Ziel folgt, ist notwendig
$$
e<2^d S_b.
$$
Denn die beiden verbleibenden Vorwärtswege haben dieselbe Anzahl ungerader Schritte und der Besucher braucht $d$ zusätzliche verkürzte Schritte. Gleichsetzen der Endwerte gibt $e=2^d S_{\rm ref,fin}-S_{\rm bes,fin}$ für die beiden endlichen normierten Konstanten aus Abschnitt 1.

**Fortsetzung in Vorwärtsrichtung.** An einer verglichenen Stelle mit zwei ungeraden Eingängen und $Y=2^dX+e$ muss $e$ für $d=0$ gerade und für $d>0$ ungerade sein. Setze
$$
z=3e+1-2^d,\qquad 3Y+1=2^d(3X+1)+z.
$$
Wenn der nächste Abschnitt direkt am gemeinsamen Ziel endet, auch bei einer verkürzten letzten Lücke, muss $z=0$ gelten. Für einen weiteren Vergleich vor dem Ziel mit Besucherabstand $g$ und Referenzabstand $v$ gilt
$$
D=d+v-g\ge0,\qquad E=z/2^g\ge0.
$$
Ein negatives $z$ scheidet aus. Bei positivem $z$ ist $t=\nu_2(z)$ entscheidend. Der volle Abstand der Referenz bis zum nächsten ungeraden Eingang ist $v=\nu_2(3X+1)$. Falls $t=d+v$, ist $g>d+v$ und damit die Fortsetzung unzulässig. Andernfalls gilt exakt $g=\min(t,d+v)$. Dieser Test lässt für die gegebene Phase höchstens eine Fortsetzung zu. Er sucht nach $z=0$. Alle übrigen Abbrüche beruhen auf notwendigen Bedingungen. Das Programm stoppt mit Fehler, falls eine Rechengrenze erreicht wird.

## 5. Zwei Fälle, die alle Besucher erfassen

### Fall A. Der Besucherrückweg wird erstmals kürzer

An der ersten negativen Längendifferenz muss zuvor $d=0$ gewesen sein, dann $g=1$ und $v=2$. Seien $x$ und $(x+c)/2$ die beiden nun erreichten ungeraden Eingänge. Aus dem vorigen Abstand $e$ ergibt sich $c=(4e-1)/3$. Da $c$ ganz und ungerade ist, ist es positiv. Stelle dem Besuchervorwärtsweg eine Halbierung voran. Die Wege ab $x$ und $x+c$ haben jetzt gleiche Länge, gleiche Anzahl ungerader Schritte und denselben Endwert. Damit ist $c$ die Differenz der normierten Konstanten, insbesondere $c<S_b$.

Die ersten beiden Bits der Referenz sind 10, beim aufgefüllten Besucher 01. Nach diesen Schritten ist der Abstand $(3c+1)/4$, also $c\equiv1\bmod4$. Ein sofortiges Treffen an dieser Stelle ist unmöglich. Falls danach weitere ungerade Schritte folgen, ist die nächste Referenzphase in $[0,L-N)$, da $v=2$. Der Test aus Abschnitt 4 startet nun mit $d=0$ und $e=(3c+1)/4$ und muss zum Ziel führen, weil die zuvor rückwärts verglichenen Längendifferenzen nichtnegativ waren.

Die Funktion batch prüft alle diese Möglichkeiten gemeinsam für ganzzahlige Phasenintervalle. Für $v=1,2$ wird das aktuelle Intervall um $L-vN$ verschoben und mit $[0,N)$ geschnitten. Als obere Grenze für $S_b$ genügt die am rechten enthaltenen Rand. Alle 16 398 372 geprüften Zustände scheiden aus, ohne dass $z=0$ erreicht wird.

### Fall B. Der Besucherrückweg bleibt mindestens so lang

Falls $q\le p$, ist der Besucherstart nach den verglichenen Rückwegen mindestens so groß wie der zugehörige Referenzwert, also mindestens $n$. Bei $q>p$ erreichen wir auf der Referenzseite $n$ und auf der Besucherseite $Y=2^d n+e$. Es bleiben $q-p$ ungerade Rückschritte übrig.

Weil $3^Q\mid n$, kann man den restlichen Besucherrückweg auch von $e$ aus ausführen. Die Differenz bleibt bei Verdopplung durch dieselbe Dreierpotenz teilbar und verliert bei einer ungeraden Inversion nur einen Faktor 3. Damit stimmen alle erforderlichen Reste vor jeder Division durch 3 überein. Für $e=0$ wäre die erste ungerade Inversion unmöglich. Für $e>0$ bleiben alle ganzzahligen Rückschritte positiv.

Schreibe den restlichen Rückweg als $R(x)=a x-b$ mit $a>0$, $b\ge0$ und $w=R(e)$. Wenn der Besucher kleiner als $n$ war, dann
$$
w+a2^d n<n,\qquad a2^d<1,\qquad 1\le w\le ae<e/2^d<S_0.
$$
Somit muss die Bahn einer der Zahlen $1,\ldots,3664765$ den Wert $e$ mit einem Multiplikator $1/a>2^d$ erreichen.

Der zweite Test durchläuft diese kleinen Bahnen. Bei Schritt $j$ mit $s$ ungeraden Eingängen ist die Bedingung $3^s/2^j>2^d$. Alle passenden $d$ mit der notwendigen Parität werden in Phase 0 geprüft. Die Iteration endet beim ersten positiven Besuch der 1. Für $w\ge2$ ist der Multiplikator dort höchstens $1/w$, danach höchstens $3/(2w)<1$. Für $w=1$ wird der erste Umlauf $1,2,1$ mitgeprüft, spätere Umläufe haben den zusätzlichen Faktor $3/4$ je Umlauf und liefern keine neuen Wert- und Exponentenpaare. Die 354 582 198 besuchten Schritte ergeben 26 598 234 zu prüfende Paare mit Vielfachheiten. Von deren 90 944 454 Fortsetzungszuständen erreicht keiner $z=0$.

Damit sind alle Besucher unterhalb von $n$ ausgeschlossen und der Satz ist bewiesen. Die beiden endlichen Rechnungen gelten unabhängig von $M$.

## 6. Exakter Treffzeitpunkt und Größenordnung

Für $M=25166$ ist $\ell=2$. Der exakte Vergleich $2<r^M<3/(1+2^{-40})$ liefert $2n<y<3n$. Nach Konstruktion ist $4\mid y$. Der letzte Abstand im Block ist 2, also gilt $4y=3x+1$ für einen ungeraden Eingang $x$. Folglich ist $y\equiv1\bmod3$. Die Zahl $m=(y-1)/3$ ist positiv, ungerade und kleiner als $n$. Es folgt $C(m)=y$. Die beiden folgenden Halbierungen der Referenz ergeben erst $y/2>n$, dann $y/4<n$. Das beweist die behaupteten exakten Zeiten.

Wählt man jeweils den kleinsten positiven Vertreter, so ist er mindestens $3^Q>2^{80}$ und höchstens $3^Q2^{LM+\ell}$. Damit ergibt sich auch
$$
\limsup_{\substack{n\to\infty\\H(n)<\infty}}\frac{H(n)}{\log_2 n}\ \ge\
\left(\frac{\log_2 3}{2}+\frac{1054}{1719}+\frac{1}{27294282}\right)^{-1}
>0{,}71142.
$$
Diese Aussage ist eine untere Schranke für mögliche Wartezeiten. Die [Collatz-Vermutung](https://lefttosolve.com/p/CollatzConjecture.collatz_conjecture/agent.txt) verlangt die 1 für jeden positiven Start. Eine allgemeine obere Trefffrist würde über starke Induktion genügen. Sie ist weiterhin offen.

## 7. Prüfung und Einordnung

Das Archiv enthält drei C++17-Programme. Benötigt werden GNU C++ auf 64-Bit-Linux und die GMP-Entwicklungsbibliothek mit C++-Headern. Die Prüfungen verwenden Assertions, die eingeschaltet bleiben müssen.

```bash
g++ -std=c++17 -O3 verify.cpp -lgmpxx -lgmp -o verify
g++ -std=c++17 -O3 example.cpp -lgmpxx -lgmp -o example
g++ -std=c++17 -O3 replay.cpp -lgmpxx -lgmp -o replay
./verify
./example --hex > rebuilt.txt
cmp rebuilt.txt start_hex.txt
./replay < start_hex.txt
```

- verify.cpp kontrolliert beide endlichen Ausschlüsse. Die größten erreichten Tiefen sind 245 und 176. Die größten Längendifferenzen sind 24 und 22. Vor jedem Rechenschritt sind Grenzen für die Ganzzahlgrößen eingebaut. Ein zusätzlicher Durchlauf mit dem Undefined-Behavior-Sanitizer war unauffällig.
- example.cpp prüft die Potenzvergleiche und berechnet den kleinsten positiven Vertreter mit 60 807 985 Bits. start_hex.txt enthält ihn hexadezimal, mit einem abschließenden Zeilenumbruch. Die SHA-256-Prüfsumme ist ceefc02da07a7fe46f6e73c66913b557e6fe0bea35c0f91f66c8e29608dd51b8.
- replay.cpp kontrolliert unabhängig von der Blockformel alle 26 524 964 verkürzten Schritte einschließlich der 16 735 390 ungeraden Eingänge und die Bedingungen an den Endwert. Es nutzt die Tatsache, dass die unteren $j$ Bits die ersten $j$ Paritäten festlegen und der obere Quotient danach mit dem Faktor $3^s$ eingeht.

**Bezug zur bisherigen Arbeit.** Die frühere Frist von 3 000 007 Schritten hielt die Höhe durchgehend unter $6n$. Hier wird der steigende Faktor $r>1$ genutzt, um die Summe $S_b$ unabhängig von der Zahl der Blöcke zu begrenzen. Die frühere Familie ab 27 modulo 4096 lieferte ebenfalls unbeschränkte Wartezeiten, aber mit einem langen Abschnitt ausschließlich ungerader Eingänge. Verwandte Arbeiten sind [rStation 180 über logarithmisch verzögerte Treffen](https://rstation.ai/problems/collatz/papers/180), [rStation 207 über kleinere Besucher](https://rstation.ai/problems/collatz/papers/207/v1) und [rStation 223 zum Verlassen des Startintervalls](https://rstation.ai/problems/collatz/papers/223). Beim Vergleich ist insbesondere zu beachten, welche der beiden Uhren beschränkt wird.
