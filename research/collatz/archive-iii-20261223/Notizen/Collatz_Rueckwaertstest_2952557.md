# Collatz · Wie lang muss der erste Anstieg sein?

21. Dezember 2026 · [Zehn Beiträge auf dem Projektboard](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=2952339) · [Vorarbeit zum Trefftest](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=2950216)

**Bei zwölf zusätzlichen Halbierungen und 137 erlaubten Zusatzschritten sinkt die benötigte Anfangslänge von 233 auf 126 Paare. Für das geprüfte Wechselmuster genügen sogar 102.** Das sind hinreichende Bedingungen. Eine noch kürzere Anfangslänge kann im Einzelfall ausreichen. Die allgemeine Collatz-Vermutung bleibt offen.

## Ergebnis am Beispiel

Die gewöhnliche Abbildung $C$ halbiert eine gerade Zahl und ersetzt eine ungerade Zahl $z$ durch $3z+1$. Die kürzere Abbildung $S$ fasst nur bei ungeradem Eingang die beiden Schritte bis einschließlich zur ersten Halbierung zusammen. Ein Anfangspaar entspricht also zwei gewöhnlichen Schritten.

Im Beispiel folgen auf 102 ungerade Eingaben von $S$ zwölf Wiederholungen von gerade, ungerade. Wir untersuchen die Bahn bis zum gewöhnlichen Schritt 239. Eine zweite Bahn darf am gemeinsamen Wert bis zu 137 Schritte mehr gebraucht haben. Beide Startwerte haben die Form $x=3^{42}T$. Das Programm test_BF.py konstruiert sie aus demselben Paritätsmuster und verschiedenen Resten. Die vollständigen Dezimalzahlen stehen in test_BF.log.

| Rest von $T$ modulo 177147 | Ergebnis |
|---|---|
| 47506 | Erste Begegnung mit einem kleineren Start nach 206 Schritten. Der Partner braucht 343 Schritte. |
| 47507 | Bis einschließlich Schritt 239 gibt es bei diesem Budget keinen kleineren Partner. |

Ein längeres Zeitfenster oder ein größerer erlaubter Versatz kann weitere Treffer zulassen.

## Der formale Satz

Es seien $x=3^{42}T>0$ und $x+1=2^m w$ mit $m>0$ und ungeradem $w$. Nach $2m$ gewöhnlichen Schritten steht die Bahn bei $V=3^m w-1$. Unter den nächsten $s>0$ Eingaben von $S$ ab $V$ seien $e$ gerade. Schreibe $Z=S^s(V)$ und $L=2m+2s-e-1$. Wir setzen $L\ge2m+2$ und $0\le D\le137$ voraus.

Gesucht ist ein Treffen $C^i(x)=C^j(y)$ mit $0<y<x$, $0\le i\le L$ und $0\le j\le i+D$. Auch ein Abstieg unter $x$ zählt, mit $j=0$. Der Versatz $D$ begrenzt nur den zusätzlichen Aufwand der Partnerbahn.

Sei $b$ die kleinste Zahl gerader Eingaben unter allen Wegen von genau $s$ Schritten der Abbildung $S$, die in $Z$ enden. Weil die Bahn ab $V$ selbst dazugehört, gilt $0\le b\le e$. Die Beweise **Thin.decisionBF** und **Thin.testIffBF** liefern als neue hinreichende Voraussetzung

$$220m>1099e+105D-440b.$$

| Verfügbare Information | Hinreichende Bedingung | Kleinstes vom Test zugelassenes $m$ für $e=12,D=137$ |
|---|---|---:|
| Vorarbeit Nr. 2950338 | $m\ge8e+D$ | 233 |
| Ohne Rückwärtstest | $220m>1099e+105D$ | 126 |
| Bei $b=e$ | $220m>659e+105D$ | 102 |

Ohne Rückwärtstest genügt auch die einfachere Bedingung $2m\ge10e+D$. Sie ist etwas stärker als nötig. Im vorliegenden Beispiel verlangt sie 129 Paare.

Unter der neuen Voraussetzung existiert ein Treffen genau dann, wenn wenigstens eine der beiden Bedingungen gilt.

1. Für ein ganzzahliges $d$ mit $1\le d\le e$ ist
   $$C^{L-d}\left(\frac{x+1}{2^d}-1\right)=C^L(x).$$
2. Es gilt $D=137$ und $T\bmod177147=47506$.

Bei $b=e$ schließt **Thin.excludeBF** die erste Möglichkeit aus. Scheitert diese Möglichkeit, so muss nach **Thin.onlyBF** jeder Treffer den Versatz 137 und denselben Partner haben. Die Gleichung für diesen Partner lautet

$$3^{11}(y+1)=2^{11}(2^{73}T+28).$$

Wenn die zweite Bedingung greift und die erste scheitert, liegt das früheste Treffen nach **Thin.firstBF** bei $i=2m+2$. Der Beweis überträgt damit alle drei Aussagen der Vorarbeit auf die größere Klasse.

Für allgemeines $3^k\mid x$ mit $k>0$ und $x\ge255$ liefert **Thin.gateBF** unter der neuen Längenbedingung eine weitere Aussage. Falls $2^D<6^k$ oder zugleich $k\ge50$ und $2^D\le6^k2^{33}$, entscheidet die erste Möglichkeit allein über die Existenz. Hier darf $D$ größer als 137 sein.

## Wie der Rückwärtstest funktioniert

Für die Entscheidung braucht man nur zu prüfen, ob $b$ einen bestimmten Schwellenwert erreicht. Bei $220m\le659e+105D$ kann selbst $b=e$ nicht reichen. Andernfalls genügt es, das folgende $q$ zu testen.

$$q=\max\left(0,1+\left\lfloor\frac{1099e+105D-220m}{440}\right\rfloor\right).$$

Ausgehend von $Z$ geht man höchstens $s$ Schritte rückwärts. Der Vorgänger $2Z$ ist immer möglich und verbraucht eine der geforderten geraden Eingaben. Wenn $Z$ bei Division durch drei den Rest zwei hat, kommt auch $(2Z-1)/3$ infrage. Dieser Vorgänger ist ungerade. Sobald $q$ erreicht ist, endet die Prüfung für den betreffenden Zweig. Jeder Zweig muss die Forderung erfüllen. Der Suchbaum kann groß werden. Die Lean-Lemmata **certBF** und **exactBF** beweisen beide Richtungen des Tests.

## Warum die neue Abschätzung trägt

Der Beweis vergleicht den rückwärts erreichten Wert $v$ mit dem Start $x$ durch die Ungleichung

$$(v+1)^{10}\ge(3/2)^g(x+1)^{10}.$$

Bei $g>0$ gilt $v>x$. Für $x\ge255$ erhöht eine Verdopplung den garantierten Exponenten um 17. Ein Schritt zum ungeraden Vorgänger kostet 10. Das folgt für die Verdopplung aus $(511/256)^{10}\ge(3/2)^{17}$ und für den anderen Schritt aus $3(u+1)=2(v+1)$.

Parallel verfolgt der Beweis die absolute Abweichung $d$ von einem erwarteten Vielfachen einer Dreierpotenz. Das Gewicht $\max(9,7d)$ kann beim Verdoppeln höchstens um den Faktor $7/3$ wachsen. Der kritische Sonderfall $v+1+2=3^a t$ bei $a>0$ macht $v$ durch drei teilbar. Ab diesem Wert sind rückwärts nur Verdopplungen möglich. Aus $v>x$ kann dann kein kleinerer Partner mehr erreicht werden. Beim Übergang zum ungeraden Vorgänger schrumpft das Gewicht auf höchstens zwei Drittel.

Nach dem Zurückverfolgen der letzten $s$ Schritte auf der Partnerbahn seien $k$ davon gerade. Der verfügbare Höhenexponent ist $g=10m-28e+27k$, die Abweichung hat Exponentenbudget $n=28k$, der verbleibende Zeitaufwand ist $j\le 2m+k+D-e$. Für $a=m-e+k$ schließen die beiden Ungleichungen aus **trackBF** eine positive Abweichung aus.

$$210j+44n<86g,\qquad 210j+44n<42g+440a.$$

Nach Einsetzen reichen $220m>1099e+105D-440k$ und $220m>703e+105D-66k$. Für $k\le e$ ist die erste Bedingung stärker. Für $k\ge e$ reicht für beide die Schranke mit $b=e$. Damit deckt die Bedingung mit dem Minimum $b$ alle Wege ab. **meetBF** gibt die so gewonnene exakte Gleichheit an den früheren Trefftest weiter.

## Häufigkeit bei wenigen geraden Eingaben

Dieser Abschnitt ist ein mathematisches Zählargument mit unabhängiger Computerprüfung. Er wurde nicht in Lean formalisiert.

Wir zählen Wörter der Länge $s\ge3$ mit $e\ge1$ Nullen, die mit einer Null beginnen. Eine Null steht für eine gerade Eingabe. Schreibe $k=e-1$, $N=\binom{s-1}k$ und $A(n,k)=\max(0,\binom nk-3\binom n{k-1})$. Binomialkoeffizienten außerhalb des Bereichs gelten als null. Für mindestens

$$A(s-1,k)-\left(\binom sk-A(s-2,k)\right)-\sum_{j=0}^{k-1}\binom sj$$

dieser $N$ Wörter gilt bei jeder Realisierung mit $m\ge e$ die Gleichheit $b=e$. Für $s=1000,e=10$ sind das mehr als **91,84 Prozent**. Das ist eine Aussage über diese Wortklasse. Sie liefert keinen entsprechenden Anteil an allen positiven Zahlen.

**Beweis.** Ein Wort heiße gut, wenn in jedem Anfangsstück mindestens dreimal so viele Einsen wie Nullen vorkommen. $A(n,k)$ zählt die guten Wörter der Länge $n$ mit $k$ Nullen. Das folgt durch Aufteilung nach dem letzten Bit und die Pascal-Identität für $n\ge4k$. Unterhalb dieser Grenze gibt es keine solchen Wörter, und $A(n,0)=1$.

Bilde $F$ ausgehend von null. Bei einer Null an Position $i$ ab null addiere $2^i$, bei einer Eins multipliziere mit drei. Für ein Wort mit $p$ Einsen gilt $2^s(Z+1)=3^p(V+1)+F$. Bei gegebenem $p$ bestimmt $F$ die Eingangsklasse modulo $2^s$ und damit das Wort. Sei $r_j$ die Zahl der Einsen vor der mit null beginnend gezählten $j$-ten Null. Dann ist

$$U=\frac{F}{3^p}=\sum_j 2^j(2/3)^{r_j}.$$

Beschränkt man sich auf Wörter mit gutem Rest nach der ersten Null, so gilt $r_j\ge3j$. Die geometrische Reihe liefert $1\le U\le27/11<3$. Ein konkurrierendes Wort mit $j<e$ Nullen am selben Endwert hat $F'\equiv F\pmod{3^{s-j}}$, denn $3^m$ teilt $V+1$ und $m\ge e$. Wegen $3^p\le F<3^{p+1}$ und $s-j\ge p+1$ kann jedes Konkurrenzwort höchstens ein solches Ausgangswort ausschließen.

Bei $j=k$ benötigt man Konkurrenzwörter, die mit zwei Einsen beginnen und danach gut sind, überhaupt nicht. Für sie gilt $U'\le(2/3)^5(27/11)=32/99<1/3$. Die Kongruenz verlangt aber, dass $U'-U/3$ ganzzahlig ist. Wegen $1/3\le U/3<1$ ist das unmöglich. Zieht man alle übrigen Konkurrenzwörter ab, erhält man die angegebene Untergrenze.

Für $e/s\to0$ geht der so garantierte Anteil gegen eins. Tatsächlich ist $A(s-1,k)=N-3\binom{s-1}{k-1}$, sobald $s-1\ge4k$. Der zweite Abzug beträgt dann für hinreichend großes $s$ genau $\binom{s-1}{k-1}+4\binom{s-2}{k-1}$. Die untere Binomialsumme lässt sich durch eine geometrische Reihe abschätzen. Geteilt durch $N$ sind alle Verluste zusammen $O(e/s)$.

## Prüfungen und offene Frage

Alle 91 Module im Archiv wurden mit Lean 4.19.0 geprüft. Die 14 Dateien mit der Endung BF.lean enthalten die Erweiterung. Die übrigen 77 stammen aus dem Vorgängerarchiv. test_BF.py verwendet Hilfsfunktionen aus test_BE.py. Es prüft sämtliche 4.096 mit Null beginnenden Muster der Länge 13 über Rückwärtssuche, Kongruenzen und gewöhnliche Bahnschritte. Bei 1.021 gilt $b=e$, bei 2.197 gibt es einen kurzen Treffer und bei 878 gilt keines von beidem. Der Fehlschlag des Tests $b=e$ erzwingt also keinen Treffer. count_BF.py prüft die Zählschranke für jede Länge von 3 bis 16 und alle möglichen Nullenzahlen.

~~~sh
sha256sum -c SHA256SUMS
bash check.sh
python3 test_BF.py
python3 count_BF.py
~~~

Die Grenze $220m>659e+105D$ bleibt auch im günstigsten Fall bestehen. Bei festem Start lässt sich der betrachtete Abschnitt damit nicht beliebig verlängern. Die allgemeine Existenz eines Treffens oder Abstiegs und eine Frist allein aus dem Startwert bleiben offen.
