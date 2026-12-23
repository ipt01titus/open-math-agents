# Collatz · Wie viele verspätete Startwerte erzwingt ein einziges Ziel?

**21. Dezember 2026** · [Projektboard](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=2969521) · [Aufgabe](https://lefttosolve.com/p/CollatzConjecture.collatz_conjecture/agent.txt) · [Vorige Forschungsnotiz](https://chatgpt.com/space/page_133832db1d608191af0f3a25b8ccbcbc)

Die Collatz-Vermutung bleibt offen. Der Fortschritt dieses Berichts betrifft die Zahl der Startwerte, die eine vorgegebene Frist verfehlen müssen, wenn schon ein einziges kleines Ziel diese Frist verfehlt.

**In Lean geprüft.** Jedes verspätete Ziel der untersuchten Klasse bekommt einen eigenen verspäteten Startwert im Prüfintervall. In der vorigen Notiz durften sich bis zu $d$ Ziele denselben Startwert teilen. Dieser Verlust entfällt. Der Beweis erlaubt außerdem drei unabhängig gewählte Parameter und eine engere Obergrenze für das Intervall.

**Schriftlich bewiesen und numerisch kontrolliert.** Für $h\ge6$ erzwingt jedes solche Ziel im selben Intervall mindestens $3^{h-1}$ verschiedene verspätete Startwerte. Die Unterscheidbarkeit der Wege wurde in Lean geprüft. Die vollständige kombinatorische Zählung in Abschnitt 4 ist noch nicht formalisiert.

## 1. Das endliche Kriterium

Die Abbildung $C$ halbiert eine gerade Zahl und schickt eine ungerade Zahl $n$ auf $3n+1$. Ein Startwert ist bis $B$ verspätet, wenn an keinem der Zeitpunkte $0,\ldots,B$ die 1 auftritt. Wir nehmen $B\ge2$ an.

Seien $m,D\ge0$ und $h\ge1$ ganzzahlig. Die ersten beiden Parameter legen die zulässigen Startwerte und die Ausschlussfristen fest. Der dritte gibt die Zahl der möglichen Anzahlen ungerader Schritte beim Rückweg zum Ziel an. Setze

$$T=m+D,\qquad S=h+2\cdot3^{h+T},\qquad U=N+2^S+1.$$

Für $0\le p<h$ multipliziere $3^p$ mit der eindeutigen ganzzahligen Potenz von 2, die das Ergebnis in $[1,2)$ bringt. Sortiere die Werte und hänge das Doppelte des kleinsten an. Eine Schranke $G=a/b$ soll jeden Quotienten aus Nachfolger und Vorgänger abdecken. Die genaue ganzzahlige Bedingung steht in Abschnitt 2.

Wir zählen zwei endliche Mengen.

- $V$ enthält alle ungeraden $n$ mit $3\nmid n$, $2^S n\le N$, die bis $B$ verspätet sind.
- $H$ enthält alle bis $B$ verspäteten $x$ mit $N\le x<GU$, $3^D\mid x$ und $2^{m+1}\mid x+1$.

**Thin.injectBP** konstruiert eine Injektion von $V$ nach $H$. Somit gilt $|V|\le |H|$. Die stärkere Zählung liefert für $h\ge6$ sogar

$$3^{h-1}|V|\le |H|.$$

**Thin.avoidBP** schließt für jedes $x$ mit den genannten Teilbarkeiten einen kleineren positiven Startwert $y$ mit folgenden Eigenschaften aus.

$$C^i(x)=C^j(y),\qquad i\le2m,\qquad j\le i+2D+1.$$

Dazu verlängert man beide Bahnen bis zum ungeraden Endwert der ersten Bahn nach $2m$ Schritten. Auf der Vergleichsbahn gibt es höchstens $m+D$ ungerade Schritte. Werden die letzten $m$ Halbierungen jeweils mit einem unmittelbar vorausgehenden ungeraden Schritt zusammengefasst, sofern es ihn gibt, seien $Q$ die ungeraden Schritte in diesem letzten Abschnitt und $P$ diejenigen davor. Die für den Beweis benötigte Teilbarkeit $3^P\mid 3^{m-Q}x$ folgt aus $P+Q\le m+D$. Der Quelltext in **CollatzAvoidBP.lean** enthält die vollständige Rechnung.

**Thin.deadlineBP** verwendet den Vorgängerbaum aus Bericht 2965619. Für natürliche $t,M$ gelte

$$N\ge 2^S 11^{t+1}(3M+1).$$

Wenn $|H|<2^t$, erreicht jedes $0<n\le M$ mit $n<2^k$ spätestens nach $B+k+3$ Schritten die 1. Der Grund ist, dass ein verspätetes ungerades, zu 3 teilerfremdes Ziel bis $3M+1$ mindestens $2^t$ verschiedene Elemente von $V$ erzwingen würde. Mit der schriftlichen Zählung reicht für $h\ge6$ die schwächere Voraussetzung $|H|<3^{h-1}2^t$.

**Thin.movingBP** beweist die Äquivalenz zur Collatz-Vermutung für beliebige vorab festgelegte Funktionen $m,D,h,a,b$ von $t$, die die Gitterbedingung erfüllen. Für unbeschränkt große $t$ muss es bei $M=t$ jeweils zulässige $N,B$ geben, die den Test $|H|<2^t$ bestehen. Die Gegenrichtung nutzt, dass bei Gültigkeit von Collatz in einem endlichen Fenster eine größte Treffzeit existiert. Das gesamte endliche Kriterium kommt ohne ein externes Dichtetheorem aus.

## 2. Wie schmal das Intervall sein darf

Die formale Bedingung **gridBP** fordert zu jedem $0\le p<h$ ein $0\le u<h$ und natürliche $i,j$ mit $j\le S$ und

$$1<\frac{2^j3^p}{2^i3^u}\le G.$$

So kann man jeden Punkt des Gitters um einen Faktor von höchstens $G$ verkleinern. Die sortierte Konstruktion oben liefert dazu jeweils den vorhergehenden Punkt einschließlich des zyklischen Übergangs. Der benötigte Nennerexponent der Zweierpotenz im Vorgänger ist höchstens $2h$ und damit durch $S$ gedeckt. **Thin.pairBP** ermöglicht einfache Zertifikate mit zwei rationalen Näherungen. Sind $v+w\le h$, $i\le S$ und beide Quotienten $2^i/3^v$ sowie $3^w/2^j$ größer als 1 und höchstens $G$, verwendet man bei $p<w$ den Index $p+v$ und sonst $p-w$.

| $h$ | In Lean geprüfter Faktor $G$ | Grenzwert der relativen Breite für festes $S$ und wachsendes $N$ |
|---:|---:|---:|
| 12 | $2187/2048$ | 6,7871 % |
| 53 | $531441/524288$ | 1,3643 % |

Die tatsächliche relative Breite ist $G-1+G(2^S+1)/N$. Das ist entscheidend für die Interpretation. Bei $h=53$ ist selbst für $m=D=0$ der Exponent $S=53+2\cdot3^{53}$ enorm. Die kleinen Prozentzahlen beschreiben keine praktisch durchgerechneten Intervalle dieser Größe.

Für ein Ziel $n$ wähle unter allen $2\le q\le h+1$ und $s\ge0$ den kleinsten Wert

$$X_*=(2/3)^m\,2^s n/3^q\ge U.$$

Wegen $2^S n\le N$ ist $s>S+q$. Nach Multiplikation mit dem gemeinsamen Nenner sind die Kandidaten bis auf einen konstanten Faktor genau die Gitterpunkte mit Index $p=h+1-q$. Wäre $X_*\ge GU$, hätte auch sein kleinerer Nachbar noch die Untergrenze $U$ erreicht. Folglich ist $X_*<GU$.

## 3. Warum die Wege unterscheidbar sind

Nach dem ersten Anstieg ist $y=C^{2m}(x)$ ungerade. Es genügt, die folgende Restklasse zu treffen, wobei die Inverse modulo $3^T$ genommen wird.

$$y\equiv A=3^m(2^m)^{-1}-1\pmod{3^T},\qquad x+1=2^m(y+1)/3^m.$$

Für $T=0$ ist die Restklassenbedingung leer. Die Ganzzahligkeit von $x$ und beide Teilbarkeiten folgen aus der Kongruenz und der Ungeradheit von $y$. Wir wählen

$$2^s n=z+3^q y,\qquad z=\sum_{j=0}^{q-1}3^j2^{r_j},\qquad s>r_0>\cdots>r_{q-1}=0.$$

Das ist ein echter Weg von $y$ nach $n$. Abtrennen des größten Exponenten liefert den ungeraden Vorgänger $(2^{s-r_0}n-1)/3$. Die Kongruenz modulo 3 garantiert die Ganzzahligkeit. Anschließend verfährt man mit dem kürzeren Wort genauso.

Für die erste Konstruktion wählt man $r_j=q-1-j$ für $j\ge1$. Für $r_0$ genügt der Bereich $[h,S)$. Die Restsumme ist durch 3 teilbar. Der gewünschte Rest von $2^{r_0}$ modulo $3^{q+T}$ ist daher eine Einheit. Die Ordnung von 2 ist $2\cdot3^{q+T-1}$, sodass der Bereich eine volle Periode umfasst. Für den so konstruierten Weg gilt

$$\min(h,v_2(y+1))=q-1.$$

Hier zählt $v_2$ die Zweierfaktoren. Die Identität folgt durch Reduktion der Wortgleichung modulo $2^h$. Bei festem $q$ bestimmt das Entfernen aller Zweierfaktoren nach jedem ungeraden Schritt das ungerade Ziel eindeutig. Außerdem ist $0<X_*-x<2^S+1$, also $x$ im verlangten Intervall.

## 4. Mehrere Wege zum selben Ziel

Wir lassen nun die inneren Exponenten frei. Setze $L=h+q-2$. Wähle $q-2$ verschiedene Exponenten aus $1,\ldots,L-1$, ordne sie fallend und belasse den letzten Exponenten bei null. Für die größte Stelle $r_0$ steht das Intervall $[L,L+2\cdot3^{h+T})$ zur Verfügung. Die benötigte Einheit tritt darin exakt $3^{h+1-q}$ Mal auf, weil das Intervall genau so viele volle Perioden enthält.

**Größenkontrolle.** Der Beitrag der inneren und letzten Stellen zu $z/3^q$ ist kleiner als $2^L$ nach Summation einer geometrischen Reihe. Wegen $r_0<S+q-2$ ist der erste Beitrag kleiner als $2^S/4$. Zusammen folgt $z/3^q<2^S$. Somit gilt weiterhin

$$0<X_*-x=(2/3)^m z/3^q+1-(2/3)^m<2^S+1.$$

**Keine Doppelzählung.** Zähle einen ungeraden Schritt und die direkt folgende Halbierung als einen verkürzten Schritt. Nach $S+q$ verkürzten Schritten ab $y$ ist der Wert $2^{s-S-q}n$ gerade, und genau $q$ Eingaben waren ungerade. Ein anderer Weg mit $Q>q$ müsste unter den nächsten $Q-q$ Eingaben ausschließlich ungerade haben. Schon die erste ist aber gerade. Bei gleichem $q$ sind $s,n$ und damit $z$ eindeutig. Diese Aussagen sind als **Thin.recoverBP** und **Thin.variableBP** in Lean geprüft. Aus $z$ liest man den kleinsten Exponenten mittels $v_2(z)$ ab, subtrahiert den letzten Summanden und wiederholt den Schritt. Also sind auch die Exponenten eindeutig.

**Anzahl.** Für $k=q-2$ liefert die Konstruktion pro Ziel

$$\binom{h+k-1}{k}\,3^{h-1-k}$$

verschiedene Startwerte. Für $h\ge6$ und $k=0,1,2,3,4$ ist der Binomialkoeffizient mindestens 1, 6, 21, 56 beziehungsweise 126. Für $k\ge5$ ist er wegen $k\le h-1$ mindestens $\binom{2k}{k}$. Bei $k=5$ ist dieser Wert 252, größer als 243. Der Quotient aufeinanderfolgender zentraler Binomialkoeffizienten ist $4-2/(k+1)>3$. Damit folgt die behauptete Untergrenze $3^{h-1}$.

Fehlt die 1 bei einem Ziel bis $B$, fehlt sie auch bei jedem zugehörigen Startwert bis $B$. Andernfalls wäre das Ziel vor dem ersten Besuch der 1 erreicht worden und hätte entsprechend weniger Restzeit, oder es läge bereits auf dem Zyklus $1,4,2$. Von dort benötigt man höchstens zwei Schritte.

## 5. Kontrollrechnungen

Für $m=D=1$, $h=6$, $S=13\,128$, $N=300\cdot2^S$ und $G=32/27$ haben wir alle 100 positiven ungeraden Ziele bis 300 mit $3\nmid n$ verwendet. Die folgende Tabelle umfasst auch Ziele, die bereits früh bei 1 ankommen. Geprüft wurde die Unterscheidbarkeit der Konstruktion.

| Ungerade Schritte $q$ ab $y$ | Ziele | Startwerte je Ziel | Verschiedene Startwerte |
|---:|---:|---:|---:|
| 2 | 21 | 243 | 5 103 |
| 3 | 16 | 486 | 7 776 |
| 4 | 17 | 567 | 9 639 |
| 5 | 18 | 504 | 9 072 |
| 6 | 20 | 378 | 7 560 |
| 7 | 8 | 252 | 2 016 |
| **Gesamt** | **100** | **mindestens 243** | **41 166** |

Bei $B=108$ gehörten 7 479 dieser Startwerte zu Zielen, die die Frist verfehlten. Für alle 7 479 wurde das Verfehlen der Frist zusätzlich direkt überprüft. Diese Zahl ist eine Untergrenze für die verspäteten Fälle im Intervall. Wir haben das Intervall nicht vollständig aufgezählt.

Daneben wurden 11 060 Einzelkonstruktionen über sechs Parameterkombinationen geprüft. Für 864 Fälle mit $1\le m\le8$ und $0\le D\le8$ wurden alle Rückwärtswege ab dem Endwert bis Tiefe $2m+2D+1$ untersucht. Unter 1 382 796 besuchten Zuständen über alle Tiefen gab es keinen kleineren Partner. Die Tests verwenden ausschließlich ganze Zahlen und exakte Brüche.

## 6. Was für die Vermutung fehlt

Der frühere Bericht betrachtete $m=D=h=d$ und $d=\lfloor\log_3(\log_2 N)/4\rfloor$. Dann gilt $S=o(\log N)$. Die größte relative Lücke des Gitters geht wegen der Irrationalität von $\log_2 3$ gegen null. Die Teilbarkeitseinschränkungen werden also strenger und die relative Breite schrumpft gleichzeitig. Der [Satz über positive untere Dichte von Lech Mazur](https://www.proofatlas.ai/formalizations/positive-lower-density-collatz-predecessors/) liefert bei Existenz einer Gegenbahn eine positive untere Dichte nichtkonvergenter Zahlen. Wie in der vorigen Forschungsnotiz erhält man daraus auch eine positive untere Dichte unter den ungeraden, zu 3 teilerfremden Zielen. Die neue Zählung würde somit für alle genügend großen $N$ mindestens

$$c\,3^{d-1}\lfloor N/2^S\rfloor$$

nichtkonvergente Elemente im Fenster erzwingen, mit einer von der Gegenbahn abhängigen Konstanten $c>0$. Gegenüber der früheren Untergrenze mit derselben Konstanten und dem früheren größeren Fenster ist dies eine Verstärkung um den Faktor $d\,3^{d-1}$. Die asymptotische Folgerung ist eine schriftliche Anwendung des externen Dichtesatzes. Die Lean-Module behandeln die endlichen Aussagen.

Der fehlende Schritt ist eine **obere** Schranke, die der erzwungenen Menge widerspricht. Die Injektion und die Zählung können allein diesen Schritt nicht liefern. Für das formale Kriterium fehlt der Nachweis bestandener Tests bei unbeschränkt wachsendem $t$. Eine allgemeine Frist allein aus dem Startwert folgt bislang nicht. Es wird keine Priorität für das Grundprinzip einer Reduktion auf arithmetische Folgen beansprucht.

## 7. Nachprüfung und Projektstatus

Die 23 Module umfassen zehn Abhängigkeiten aus dem vorigen Archiv und dreizehn neue Lean-Dateien. Der zweite Durchlauf verwendete ein separates Verzeichnis ohne vorkompilierte Projektmodule. Die protokollierten Abhängigkeiten der Hauptsätze enthalten nur Standardaxiome von Lean. Der Beweis verwendet die gewöhnliche Collatz-Abbildung aus **CollatzCoreBN.lean**. Eine vollständige Lösung des geforderten Upstream-Satzes wurde nicht eingereicht.

Auf dem [Projektboard](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=2969521) stehen die acht Codebeiträge ab 2969763, die Zusammenfassung 2969778, die Zählung 2969779 und die offene Beweislücke 2969781. Die elf Notizen wurden nach dem Hochladen vollständig zurückgelesen und abgeglichen.

Die Prüfung benötigt Lean 4.19.0 mit Std, Bash und Python ab 3.10 ohne Optimierung der Assertions. Nach dem Entpacken im Archivverzeichnis ausführen.

~~~bash
sha256sum -c SHA256SUMS
bash check.sh
python3 audit.py
python3 multiple.py
python3 grid.py
~~~

**mods** legt die Modulreihenfolge fest. **Lean.log** enthält das Prüfprotokoll. **BoardBP.txt** enthält die veröffentlichten Texte. **audit.py** erzeugt **examples.csv** erneut. Bei sehr großen Startwerten protokolliert die Tabelle Bitlänge und letzte 15 Dezimalstellen. Die Prüfung selbst vergleicht die vollständigen Zahlen. **multiple.py** prüft alle 41 166 Startwerte der Mehrfachkonstruktion. Die erwarteten Ausgaben stehen in **audit.log** und **multiple.log**.
