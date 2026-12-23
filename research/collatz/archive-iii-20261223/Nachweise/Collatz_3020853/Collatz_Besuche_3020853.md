# Wie viele verschiedene Werte reichen für ein Treffen?

**Collatz-Forschungsnotiz DL · 23. Dezember 2026**  
[Projektbeiträge ab 3020853](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=3020745) · [Vorgänger DK](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=3019700)

## 1. Bedingte Frist allein aus dem Startwert

Sei $n\ge 2^{71}$ ungerade. Wir schreiben $x_0=n$ und halbieren gerade Zahlen. Ungerade $x$ ersetzen wir durch $(3x+1)/2$. Das ist die verkürzte Abbildung $T$. Unter den ersten $t$ Eingaben $x_0,\ldots,x_{t-1}$ seien $d_t$ ungerade. Der reine Multiplikationsfaktor ist $f_t=3^{d_t}/2^t$.

Setze $H=\lfloor n/2048\rfloor$ oder wähle eine kleinere natürliche Zahl. Zähle die **verschiedenen Werte** $x_t$ zu Zeiten $1\le t\le H$ mit

$$4000\cdot 3^{d_t}\le4001\cdot 2^t.$$

Sind es mindestens $\lceil n/6\,388\,000\rceil$, so gibt es einen positiven Start $b<n$, dessen Bahn einen gemeinsamen Wert mit der Bahn von $n$ hat.

| Schrittzählung | Ab $n$ | Ab $b$ |
|---|---:|---:|
| Verkürzt | $H+56$ | 3 |
| Gewöhnlich | $H+\lceil631H/1000\rceil+92$ | 5 |

Die Zahlen sind Obergrenzen. Die beiden Bahnen dürfen den gemeinsamen Wert zu verschiedenen Zeiten annehmen. Im genannten Zeitfenster sinkt die erforderliche Anzahl gegenüber DK um den Faktor $6\,388\,000/111\,000\approx57{,}55$ vor Rundung. DK erlaubt auch längere Zeitfenster, verlangt dort aber Verschiedenheit aller Werte bis $H$. Hier darf ein Wert mehrfach vorkommen und zählt dann nur einmal.

**Grenze des Ergebnisses.** Für eine vollständige Induktion müssten wir für jeden verbleibenden Start ein Treffen oder einen Abstieg erzwingen. Es fehlt insbesondere eine untere Schranke für die Zahl der Besuche. Die bisherige Rechnung liefert eine obere Schranke, falls alle Treffen ausbleiben. Bei $n=2^m-1$ sind die ersten $m$ Eingaben ungerade, denn $x_i=3^i2^{m-i}-1$ für $0\le i\le m$. Bis dahin gibt es keinen gezählten Besuch. Das widerlegt eine feste Beobachtungsdauer für alle Starts. Über $H=\lfloor n/2048\rfloor$ entscheidet dieses Beispiel nichts.

## 2. Beweis des endlichen Kriteriums

**Lage der Besuche.** Sobald $x_t<n$ für $t\le H$, wählen wir $b=x_t$. Dann ist $f_t<1$. Andernfalls gilt bis $H$ überall $x_i\ge n$. Wegen $3^{631}>2^{1000}$ hat jeder gezählte Zeitpunkt $d_t\le\lceil631H/1000\rceil$. Eine Überschreitung ergäbe $3^{d_t}>3\cdot 2^H$. Damit gilt $2048000 d_t\le632 n$. Durch Multiplikation der einzelnen Schritte folgt

$$
\frac{x_t}n=f_t\prod_{i<t,\ x_i\text{ ungerade}}\left(1+\frac1{3x_i}\right)
\le \frac{4001}{4000}\frac1{1-632/6144000}<\frac{2801}{2800},
$$

da $e^u\le1/(1-u)$ für $0\le u<1$. Weil der erste Schritt ungerade ist, bleibt $x_t$ ab Zeit 1 teilerfremd zu 3.

**Kleine Vorgänger.** Von $y=x_t$ aus prüfen wir $z=T^j(y)$ für $0\le j\le56$. Dabei ist $a$ die Zahl der ungeraden Eingaben auf diesen $j$ Schritten. Die folgende Tabelle wird von oben nach unten angewandt. Die angegebenen Vorgänger $b$ sind positiv und höchstens $m(z)z$.

| Fall | $b$ | $m(z)$ | Verkürzte Schritte bis $z$ |
|---|---:|---:|---:|
| $z=8\pmod9$ | $(4z-5)/9$ | $4/9$ | 2 |
| Sonst $z=2\pmod3$ | $(2z-1)/3$ | $2/3$ | 1 |
| $z=4\pmod9$ | $(8z-5)/9$ | $8/9$ | 3 |
| Sonst | $z$ | 1 | 0 |

Beim ersten $m(z)3^a/2^j<1999/2000$ lagen alle vorigen lokalen Faktoren bei mindestens $1999/2000$. Teilt man den aktuellen Wert durch seinen lokalen Faktor, erhöht ihn ein ungerader Schritt um den Kehrwert des Dreifachen des bisherigen Faktors, also um weniger als eins. Gerade Schritte ändern den normierten Wert nicht. Daher

$$b\le m(z)z < (1999/2000)(y+56)<n.$$

Da $4\cdot3^{37}>9\cdot2^{56}$, gilt beim Treffer $a\le36$. Das ergibt höchstens $56+36=92$ zusätzliche gewöhnliche Schritte. Die Vorgänger benötigen höchstens zwei ungerade Eingaben und damit höchstens fünf gewöhnliche Schritte.

**Zählung.** Der Rest modulo 9 und das Paritätswort der Länge $j$ legen genau eine Klasse modulo $P_j=9\cdot2^j$ fest. Tatsächlich erhält Addition von $2^i$ die ersten $i$ Entscheidungen und ändert den Wert danach um eine ungerade Dreierpotenz. Somit wechselt die nächste Parität. Der chinesische Restsatz verbindet das Wort mit dem Rest modulo 9.

Wir starten mit den sechs Einheiten modulo 9, jeweils mit $a=0$. Auf jeder Stufe werden die Treffer entfernt. Die übrigen Zustände $(a,r)$ gehen nach $(a,5r)$ und $(a+1,6r+5)$ über, jeweils modulo 9 in der zweiten Komponente. Sei $r_j$ die Zahl der verbliebenen Klassen nach Test $j$. Die beiden unabhängigen Zählrichtungen liefern

$$r_{56}=260646306034252,\qquad D=r_{56}/P_{56},\quad E=9+\sum_{j=0}^{55}\max(0,r_j-DP_j).$$

Ein halboffenes Intervall der Länge $W$ enthält höchstens $DW+E$ verbliebene Kandidaten. Teile seine ganzzahligen Punkte in vollständige Perioden der Stufe 56. Zerlege den Rest binär in höchstens eine Periode jeder kleineren Stufe und bis zu acht Punkte. Wer Stufe 56 überlebt hat, war auf jeder dieser früheren Stufen dabei. In $E$ ist auch die Rundung auf ganze Punkte enthalten. Exakt gilt

$$D/2800+E/2^{71}<1/6388000.$$

Für $W=n/2800$ reichen die Kandidaten damit nicht aus, um alle gezählten Werte zu erklären. Mindestens ein Treffer folgt.

## 3. Warum bei großen Starts eine sublineare Schwelle möglich ist

Hier ist die Zeitspanne beliebig. Sei $\alpha=\log_3 2$ und $h=-\alpha\log_2\alpha-(1-\alpha)\log_2(1-\alpha)\approx0{,}94995553$.

### Alle kleinen Eingaben gemeinsam verschieben

Auf einem endlichen Bahnabschnitt mit paarweise verschiedenen positiven Eingaben liegen höchstens

$$k+\sum_{4\cdot3^d>2^k,\ 0\le d\le k}\binom kd$$

Eingaben in $[2^{k-1},2^k)$ für $k\ge1$. Betrachte alle Eingaben unter $2^k$, überspringe höchstens $k$ am Ende und gehe jeweils genau $k$ Schritte weiter. Die Bilder sind verschiedene Eingaben des Abschnitts. Unterhalb von $2^{k-1}$ können höchstens so viele Bilder liegen, wie dort Eingaben vorhanden waren. Diese Anzahl kürzt sich heraus. Für die übrigen Bilder gilt mit $d$ ungeraden Schritten

$$2^k(T^k(x)+1)\le3^d(x+2^k).$$

Die Ungleichung folgt durch Induktion, siehe Lag.lean. Somit muss $4\cdot3^d>2^k$ gelten. Eine vollständige Paritätsperiode liefert die behauptete Anzahl.

Die Summe beginnt bei $d=\alpha k+O(1)$. Die Quotienten aufeinanderfolgender Binomialkoeffizienten liegen dort für große $k$ gleichmäßig unter 1. Mit der Stirlingformel folgt $O(2^{hk}/\sqrt{k})$. Die Summe der Kehrwerte aller Eingaben ab Höhe $n$ ist daher $O(n^{h-1}/\sqrt{\log n})$, unabhängig von der Länge. In count.py wird nach Stufe $K$ mit $21\mid K+1$ für den Rest die Obergrenze
$(2K+4)2^{-K}+192\cdot2^{-(K+1)/21}$ addiert. Dazu gewichtet man Wörter mit $(5/3)^d$. Der Anteil der gezählten Wörter ist höchstens $(4/3)^k(3/5)^{\alpha(k-2)}\le3\cdot2^{-k/21}$, und $2^{-1/21}<31/32$.

### Die zweite Zählung in einem kürzeren Intervall

Angenommen, bis $H$ gibt es keinen Abstieg unter $n$. Zähle ausschließlich **Erstbesuche** $x_t$ mit $f_t\le1+u$, wobei $u=n^{h-1}/\sqrt{\log n}$. Ein Erstbesuch bedeutet, dass der Wert zuvor überhaupt nicht auftrat. Dann ist auch der ganze Abschnitt davor wiederholungsfrei, weil die Folge deterministisch ist. Die Produktschätzung aus Abschnitt 2 beschränkt alle diese Werte auf $[n,n+W)$ mit $W=Cnu$ für hinreichend großes konstantes $C$.

Setze $k=\lceil\log_2 W\rceil$ und lasse höchstens die letzten $k$ Zeiten weg. Alle lokalen Faktoren der nächsten $k$ Schritte nach jedem betrachteten Zeitpunkt bleiben für großes $n$ strikt über $2/3$. Andernfalls wäre der Wert beim ersten Verstoß höchstens $(2/3)(n+W+k)<n$. Voranstellen eines ungeraden Schritts ergibt ein Paritätswort der Länge $k+1$, dessen sämtliche nichtleeren Anfangsstücke Faktor größer als 1 haben. Jeder mögliche Worttyp kommt für die gezählten Werte höchstens einmal infrage, da $W\le2^k$.

Sei $A_j$ die Zahl der Wörter mit strikt positiven Teilsummen der logarithmischen Zuwächse $\log(3/2),-\log2$. Sei $B_j$ die Zahl mit positiver Gesamtsumme. Die Sparre-Andersen-Identität liefert

$$\sum_{j\ge0} A_jz^j=\exp\left(\sum_{j\ge1} B_jz^j/j\right).$$

Zur Begründung markiere die Buchstaben mit verschiedenen Etiketten. Störe ihre Zuwächse minimal, sodass verschiedene nichtleere Teilmengen verschiedene Mittelwerte haben und alle Summenvorzeichen erhalten bleiben. Das ist möglich, weil keine nichtleere Summe null ist. Betrachte Permutationen der Etiketten mit positiver Summe in jedem Zyklus. Ziehe je Zyklus seinen Mittelwert von den Zuwächsen ab und starte nach dem Minimum der zentrierten Teilsummen. So liegt der Weg innen über der Verbindungsgeraden. Aneinanderreihen nach steigendem Mittelwert liefert einen Weg mit positiven Teilsummen. Umgekehrt zerlegt die untere konvexe Hülle diesen Weg wieder in die Zyklen, da die erste und damit jede Steigung positiv ist. Auf $j$ Etiketten gibt es $(j-1)!B_j$ zulässige einzelne Zyklen samt Buchstabenwahl. Die Exponentialformel für Mengen von Zyklen und Division durch die Fakultät liefern die Identität.

Wieder gilt $B_j=O(2^{hj}/\sqrt j)$. Die Folge $c_j=B_j2^{-hj}/j$ ist summierbar mit Summe $S$ und $c_j\le C'j^{-3/2}$. Bei $m$ positiven Summanden mit Summe $j$ ist mindestens einer $\ge j/m$. Der Koeffizient der $m$-ten Potenz der skalierten Reihe ist damit höchstens $C'm^{5/2}j^{-3/2}S^{m-1}$. Nach Summation mit $1/m!$ folgt $A_j=O(2^{hj}/j^{3/2})$. Einsetzen von $k$ ergibt für die Anzahl der Erstbesuche

$$O\left(\frac{n^{h^2}}{(\log n)^{(3+h)/2}}\right),\qquad h^2\approx0{,}90241550.$$

Für festes $u=1/4000$ ergibt dieselbe Rechnung mit $W=n/1000$ für genügend große $n$ die Schranke $O(n^h/(\log n)^{3/2})$. Diese Aussagen haben andere Voraussetzungen als die konkrete Frist in Abschnitt 1. Aus einer oberen Schranke ohne Abstieg folgt keine Garantie, dass eine Bahn die Schwelle überschreitet.

## 4. Prüfstatus

Im entpackten Archiv mit Bash, Python 3 ohne Optimierung und Lean 4.19.0 genügt der Aufruf von `bash check.sh`. Die Programme prüfen die Zählungen der Stufen 0 bis 56 vorwärts und rückwärts, die Restklassen direkt bis 15 und die Rekursion für $A_j$ bis 149. Die Ausgaben von count.py enthalten auch illustrative Einzelwerte für andere Fenster. Die Vergleiche der Schranken erfolgen als Bruchrechnung.

Lag.lean prüft die affine Abschätzung, die Bedingung für große Bildwerte sowie die arithmetischen Schlussfolgerungen aus den Zählungen. Sieve.lean aus DK prüft insbesondere die konkreten Vorgänger. Die kombinatorischen Argumente und die gesamte Collatz-Vermutung sind nicht formalisiert. BoardDL.txt enthält die englischen Projektbeiträge.
