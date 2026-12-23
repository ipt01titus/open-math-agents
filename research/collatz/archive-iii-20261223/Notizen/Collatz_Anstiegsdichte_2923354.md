# Collatz – Was bringen spätere Schnittpunkte im ersten Anstieg?

20. Dezember 2026 · [Projektbeiträge 2923339, 2923353 und 2923354](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=2923271)

## Ergebnis und Reichweite

Sei $C$ der gewöhnliche Collatz-Schritt. Fixiere $m\ge 2$ und betrachte positive $x>1$ mit $2^m\mid x+1$. Die ersten $m$ Paare aus Verdreifachung mit Addition von eins und Halbierung bilden einen Anstieg. Setze

$$V_r=C^{2r}(x)=3^r(x+1)/2^r-1,\qquad T_r=C^{2r-1}(x)=2V_r.$$

Gesucht ist ein $0<y<x$ mit $C^j(y)=T_r$ für ein $1\le r\le m$ und $0\le j\le B(x)=\lfloor x^{1/32}\rfloor$. Sei $D_m$ der Grenzanteil erfolgreicher $x$ unter den betrachteten Starts bis zu einer wachsenden Grenze. $D_1$ bezeichnet den Anteil bei Beschränkung auf $T_1$ in derselben Klasse. Dieser hängt nach [Vorarbeit 2922130](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=2921916) nicht von $m$ ab.

$$0{,}00019456<D_m-D_1<0{,}0010285.$$

Der Zusatznutzen liegt also zwischen **0,019456 und 0,10285 Prozentpunkten**. Mit den bisherigen Schranken für $D_1$ folgt $48{,}126450\%<D_m<48{,}973434\%$. Alle Schranken gelten für jedes feste $m$ mit denselben Konstanten. Sie gelten auch, wenn die Länge des ersten Anstiegs genau $m$ beträgt, also $x+1\equiv 2^m\pmod {2^{m+1}}$.

Die untersuchten Ziele decken alle Schritte 1 bis $2m-1$ ab. Die Zwischenwerte $V_r$ für $r<m$ sind ungerade und größer als $x$. Eine kleinere Bahn kann sie nur über $2V_r$ erreichen. Die letzte Halbierung zu $V_m$ ist ausdrücklich ausgeschlossen, denn dieses Ziel kann gerade sein und einen weiteren Vorgänger haben. Aussagen über längere Suchzeiten, jeden einzelnen Start oder eine beliebig mit $x$ wachsende Anstiegslänge folgen daraus nicht. Die Collatz-Vermutung bleibt offen.

## Ein Beispiel mit festem Partner

Für jedes natürliche $t$ einschließlich null gilt

$$x=62739+78732t,\quad y=52223+65536t,\quad 0<y<x,\quad C^{26}(y)=C^3(x).$$

Thin.gainAQ beweist diese Identität in Lean. Für $t=0$ ist der Treffpunkt 282328. Der Zeuge liegt erst ab $x\ge26^{32}$ innerhalb des gewählten Budgets. Die Identität allein schließt frühere Treffer mit anderen Partnern nicht aus.

## 1. Von Treffern zu kurzen Rückwärtswegen

Verwende den verkürzten Schritt $S$, der bei ungeradem Eingang auch die folgende Halbierung ausführt. Hänge an den Treffer bei $T_r$ eine Halbierung an. Das ergibt $S^h(y)=V_r$ mit $h+o=j+1$, wobei $o$ die Zahl ungerader Eingaben ist. Umgekehrt führt ein solcher Weg mit $h>0$ im vorletzten gewöhnlichen Schritt über $T_r$ (Thin.decomposeAP und Thin.preAA).

Im Block $N=2^k\le x<2N$ setze $s=\lfloor0{,}63k\rfloor$. Für jedes Ziel wähle einen Partner mit minimalem $j$. Bei $h>s$ ist $S^s(y)\ge x$, sonst könnte man dort neu starten. Wie in der beigefügten Vorarbeit folgt aus Thin.longAP, Thin.unitAP und Thin.repeatsAP für höchstens $2N\,2^{-s/20}$ verschiedene $y<2N$ diese Möglichkeit. Weil $T_r$ injektiv ist, bestimmt jedes Tripel $(r,y,j)$ höchstens ein $x$. Der Anteil solcher Ausnahmefälle im ganzen Block ist $O(mN^{-1/4000})$ und verschwindet auch relativ zur festen Startklasse.

Für $h\le s$ ist $h\ge r$, weil $S(z)+1\le 3(z+1)/2$ und $y<x$. Thin.errorZ liefert

$$2^{h-r}3^r(x+1)=3^o(y+1)+c,\qquad 0\le c\le3^h\le x.$$

Wäre der linke Koeffizient mindestens $3^o+1$, wäre die rechte Seite zu klein. Gleichheit der Koeffizienten erzwingt $h=r=o$ und damit $y=x$. Folglich $2^{h-r}<3^{o-r}$ und $o>r$.

## 2. Alle möglichen Abzweigungen zusammenfassen

Die Umkehrungen von $S$ sind $z\mapsto2z$ und $z\mapsto(2z-1)/3$ bei $z\equiv2\pmod3$. Wähle das kleinste erreichbare $r$. Für $r\ge2$ muss der erste Rückwärtsschritt verdoppeln. Sonst wäre man bei $V_{r-1}$, also wäre auch $T_{r-1}$ bereits erreicht.

Nach $i\le r$ Divisionen und $d$ Verdopplungen hat der laufende Wert die Form

$$z+1=2^d3^{r-i}(x+1)/2^{r-i}-a.$$

Der Versatz beginnt bei null, geht beim Verdoppeln in $2a+1$ und beim Dividieren in $2a/3$ über. Letzteres ist genau bei $3\mid a$ möglich, solange $i<r$. Halte bei der $r$-ten Division. Dann ist $a$ positiv und gerade, $a<2^d$ und $z=2^d(x+1)-1-a$. Aus der Parität lässt sich der letzte Schritt eindeutig zurücknehmen. Daher gibt es für jedes $d$ über alle $r$ höchstens $2^{d-1}$ Endversätze. Thin.sizeAQ, Thin.uniqueAQ und Thin.followAQ prüfen die Größenabschätzung, die Eindeutigkeit der Zähler und die Vorwärtsrechnung.

Verfolge ab hier beide Umkehrungen weiter. Starte mit $(p,q)=(d,0)$, erhöhe $p$ bei jedem Schritt und $q$ bei jeder Division. Stoppe erstmals bei $2^p<3^q$. Nach Abschnitt 1 muss diese Grenze auf einem kurzen Trefferweg überschritten werden. Jede Division legt eine weitere ternäre Ziffer von $x$ fest, weil der Koeffizient im Zähler eine Zweierpotenz ist. Das Wort bestimmt genau eine Klasse modulo $3^q$. Umgekehrt ergibt es für hinreichend große passende $x$ einen positiven Partner unter $x$, weil seine affine Steigung $2^p/3^q<1$ ist. Seine feste Laufzeit passt schließlich ins Budget.

Das Gewicht $W(p,q)=3^q/4^p$ teilt sich auf die beiden Kinder exakt im Verhältnis 1 zu 3 auf. Beim Stopp dominiert es die Klassenmasse $3^{-q}$. Deshalb summieren sich alle Stoppmassen unter einem Versatz auf höchstens $4^{-d}$. Das gilt durch Abschneiden bei endlicher Tiefe und Grenzübergang. Auch die Familien für $r=1$ sind summierbar, siehe Abschnitt 4.

Der chinesische Restsatz erhält die relativen Massen unter der festen Zweierbedingung. Endliche Vereinigungen geben untere Schranken. Für die obere Schranke bleiben neben den Ausnahmen nur später gestoppte Wörter bis Tiefe $s$. Die Zählfehler im Block betragen höchstens $O(m2^s)$, da jedes Ziel höchstens so viele binäre Wörter bis zu dieser Tiefe hat. Das gilt auch für Teilblöcke. Der Rest der summierbaren Massen verschwindet mit wachsender Abschneidetiefe. Summieren über die Blöcke beweist die behauptete Existenz der Grenzanteile.

## 3. Obere Schranke über alle Anstiegslängen

Für $d>25$ ist die Summe höchstens $\sum_{d>25}2^{d-1}4^{-d}=2^{-26}$. Für $d\le25$ zählt exact.py alle Versätze mit $r\ge2$. Pro Versatz zählt mass die ersten Überschreitungen nach $(p,q)$ bis $p=384$ und addiert für alle lebenden Wörter das verbleibende Gewicht. Die Summe einschließlich des Restes ist kleiner als 0,001028335. Überlappungen können diese obere Schranke nur verkleinern.

validate.py berechnet dieselben 21 Schranken unabhängig über Binomialkoeffizienten. Ein erster Stopp mit $q$ Divisionen ist nur bei $p=\lfloor\log_2(3^q)\rfloor$ möglich. Von den Wörtern mit letzter Division werden diejenigen mit früherem Stopp nach ihrem ersten Stopp abgezogen. Ersetzt man im Anfangsgewicht für jeden Stopp sein Gewicht durch seine Klassenmasse, erhält man genau die Rechnung aus mass.

## 4. Untere Schranke nach Abzug früherer Treffer

Der Versatz $(d,r,a)=(5,2,14)$ liefert $z=32x+17$. Seine Stopps bis $p=19$ ergeben nach Entfernen enthaltener Klassen eine disjunkte Liste. Um echte Zusatztreffer zu zählen, wird für jede Klasse $x=b\pmod M$, $M=3^v$, der bedingte Anteil möglicher Treffer bei $T_1$ nach oben abgeschätzt.

Für $T_1$ muss vor der ersten Rückwärtsdivision eine gerade Anzahl $d\ge0$ von Verdopplungen liegen, da $V_1\equiv2\pmod3$. Nach dieser Division ist $z=2^dx+(2^d-1)/3$. Für $d<32$ verfolgt overlap die durch $b$ erlaubten Wege bis zum ersten Stopp oder bis $q=v$ oder $p=32$. Solange $q<v$ ist die nächste Teilbarkeit für die gesamte Klasse bestimmt. Ein Stopp zählt höchstens eins, ein offener Zweig höchstens $\min(1,MW(p,q))$, da die Bedingung die unbedingte Masse höchstens mit $M$ multipliziert. Für gerade $d\ge32$ kommen höchstens $16M/(15\cdot4^{32})$ hinzu. Der Abzug berücksichtigt damit auch beliebig tiefe erste Treffer im Grenzwert.

Für die 62 Klassen mit positivem verbleibendem Beitrag ergibt die Summe aus Restanteil geteilt durch $M$ genau

$$298023923249281698313/1531774393324418409431040>0{,}00019456.$$

## Prüfstand und Reproduktion

Die Dichteaussage ist ein mathematischer Beweis mit externer rationaler Rechnung. Lean 4.19.0 mit Std prüft die genannten Hilfssätze und die ganze Beispielklasse. Die öffentliche Fassung der drei Beiträge wurde zurückgelesen und mit den lokalen Fassungen verglichen. Das Archiv enthält die Vorarbeit mit ihren Prüfprotokollen, die neuen Module, die Berechnungen und den Text der Beiträge.

Im entpackten Archiv mit Lean 4.19.0 und Python ab 3.8 ausführen

```bash
sha256sum -c SHA256SUMS
bash check.sh
python3 exact.py >run.log
python3 validate.py
```
