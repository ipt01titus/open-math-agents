# Wie viele ungerade Blöcke braucht ein ausgebliebener Collatz-Abstieg?

**Forschungsnotiz DI · 23. Dezember 2026 · [Left to Solve ab Beitrag 3016894](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=3016601)**

## Ergebnis und Reichweite

Wir betrachten den ersten Zeitpunkt, zu dem der multiplikative Anteil der verkürzten Collatz-Bahn unter eins sinkt. Sei $s$ die Zahl der maximalen Blöcke ungerader Eingaben bis zu diesem Zeitpunkt. Falls der Endwert noch mindestens so groß ist wie der Startwert $n$, schreiben wir ihn als $n+u$ mit $u\ge 0$.

**Für $n\ge 2^{71}$ ergibt das folgende Argument $s-u\ge161$, sofern die unten genannten allgemeinen Tabellenwerte stimmen.** Bis einschließlich 160 Blöcken ist der Endwert also kleiner als $n$. Bei 163 Blöcken könnte er höchstens $n+2$ sein. Die Ungleichung gilt auch für beliebig viele Blöcke. Der Beweis setzt voraus, dass der betrachtete Zeitpunkt existiert.

| Untere Grenze für $n$ | Ohne Blocktabellen | Mit allgemeinen Blocktabellen |
|---|---:|---:|
| $28\cdot10^{18}$ | $s-u\ge83$ | $s-u\ge151$ |
| $2^{71}$ | $s-u\ge93$ | $s-u\ge161$ |

Alle vier Ergebnisse verwenden die Abschätzungen von Rhin und Bugeaud–Laurent. Lässt man den letzten Schritt mit Bugeaud–Laurent weg, sinkt jede Untergrenze um eins. Die stärkere Spalte übernimmt 500 externe obere Schranken aus der Arbeit von freelan_lab. Wir haben die Daten und ihre Verwendung überprüft, die aufwendige ursprüngliche Erzeugung der Tabellen aber nicht wiederholt.

Für alle $n\ge2$ folgt die erste Zeile mit [Rozier und Terracol, Korollar 5.4](https://arxiv.org/pdf/2502.00948). Die zweite Zeile lässt sich unter einer weiteren Voraussetzung auf alle $n\ge2$ übertragen. Die [Bahnrekorde von Bařina](https://pcbarina.fit.vutbr.cz/path-records.htm) müssen dafür vollständig genug sein, um für alle Starts unter $2^{71}$ einen Maximalwert unter $2^{140}$ zu garantieren. Die reine Konvergenzprüfung würde dafür nicht ausreichen.

**Vergleich mit der Literatur.** [Elias De Jesús, Theorem 8](https://hexagonmath.org/pdf/2611.00459v4) schließt bis zu 81 Blöcke aus. Dort steht auch schon die aus unserer [Notiz DH](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=3015615) bekannte Mindestzeit von 10 439 860 591 verkürzten Schritten. Die hier untersuchte Größe $s-u$ berücksichtigt zusätzlich die Höhe des Endwerts. Wir verbinden das Verfahren von De Jesús mit den Abschätzungen für aufeinanderfolgende Anstiege von Alick, Marshall und [freelan_lab, Beitrag 206](https://rstation.ai/problems/collatz/papers/206/v1). Der Beweis verwendet keine Rückkehr zum Startwert. Ein Anspruch auf Erstveröffentlichung ist damit nicht verbunden.

## 1. Was gezählt wird

Für die Rechnung halbiert $T$ gerade Zahlen und schickt ungerade $x$ auf $(3x+1)/2$. Nach $k$ Schritten mit $d$ ungeraden Eingaben beträgt der Faktor $3^d/2^k$. Die gewöhnliche Folge aus dem [Lean-Ziel](https://lefttosolve.com/p/CollatzConjecture.collatz_conjecture/agent.txt) braucht für denselben Weg $k+d$ Schritte. Die zusätzlichen Zwischenwerte $3x+1$ können keinen früheren Abstieg verursachen. Die 1 erfüllt das Projektziel bereits zur Zeit null.

Sei $k\ge1$ die erste Zeit mit Faktor unter eins. Alle vorherigen Faktoren sind mindestens eins. Der additive Anteil ist nichtnegativ, also liegt jeder frühere Wert mindestens bei $n$. Ein ausbleibender Abstieg erfordert einen ungeraden Start und einen abschließenden geraden Schritt. Deshalb gilt $d\ge1$, $k=\lceil d\log_2 3\rceil\le 2d$ und $\Lambda=k\ln2-d\ln3>0$.

Beispielsweise erreicht $n=27$ bei $k=59$ den Wert 23. Es gab 37 ungerade Eingaben in 15 Blöcken. Das sind 96 gewöhnliche Schritte.

## 2. Wie der Endwert die Anzahl der Blöcke einschränkt

Am Anfang von Block $i$ heißen der Bahneintrag $x_i$ und der bisherige Faktor $R_i$. Es ist $x_1=n$, $R_1=1$. Die Länge des ungeraden Teils ist $a_i=v_2(x_i+1)$, weil sich $x+1$ bei jedem ungeraden Schritt mit $3/2$ multipliziert. Darauf folgen $b_i\ge1$ Halbierungen. Nur die letzte Folge von Halbierungen kann vorzeitig enden. Mit $x_{s+1}=y$ gilt

$$
2^{a_i+b_i}x_{i+1}=3^{a_i}(x_i+1)-2^{a_i}.
$$

Setzt man $w_i=(1-(2/3)^{a_i})/R_i$, so erhält man nach Division durch den jeweiligen Faktor und Summation

$$
x_i=R_i\left(n+\sum_{j<i}w_j\right),\qquad
y=e^{-\Lambda}\left(n+\sum_iw_i\right).
$$

Wegen $R_i\ge1$ liegt jedes $w_i$ streng zwischen null und eins. Im Fall $y=n+u\ge n$ liefert $e^\Lambda>1+\Lambda$ daher

$$
\boxed{\sum_i(1-w_i)+n\Lambda<s-u.}
$$

Insbesondere ist $0\le u<s$. Wir nehmen zum Widerspruch $s-u\le K$ für eine der getesteten Zahlen $K\le160$ an. Wir setzen $n\ge B$ gemäß der Tabelle voraus. Dann ist $n<K/\Lambda$. Außerdem haben höchstens 160 Blockanfänge $R_i\ge1024$, denn jeder solche Index trägt mindestens $1023/1024$ zur Summe bei.

## 3. Warum eine endliche Rechnung ausreicht

Seien $2^j\le d<2^{j+1}$, $H=14(j+2)+20$ und $L=\log_2 3$. Nach Rhin in der Form von Rozier und Terracol, Proposition 6.3, ist $\Lambda\ge k^{-13.3}>(2d)^{-14}$. Daher gilt $n<160\cdot2^{14(j+2)}$. Für $R_i<1024$ folgt aus $x_i<1024(n+s)$ und $s\le d$ die Schranke $h_i=\log_2(x_i+1)\le H$.

Wir beginnen an jedem solchen Index ein neues Teilstück. Das erste beginnt bei $n$. Jedes enthält höchstens 161 Blöcke. Aus $a_i\le h_i$ und $h_{i+1}\le h_i+(L-1)a_i\le Lh_i$ folgt

$$
d\le s G H,\qquad G=\sum_{i=0}^{160}L^i.
$$

Noch fehlt eine Schranke für $s$, weil $u$ groß sein könnte. Wir gruppieren die Faktoren $R_i$ in disjunkte Nachbarpaare. Ist einer mindestens zwei, liefert das Paar mindestens $1/2$ zur Summe aus Abschnitt 2. Andernfalls gilt

$$
0<|\ln(R_{i+1}/R_i)|=|a_i\ln3-(a_i+b_i)\ln2|.
$$

Hier ist $a_i\le H$ und $a_i+b_i\le2H$, da das Verhältnis größer als $1/2$ ist. Rhin liefert die Untergrenze $(2H)^{-14}$. Der größere der beiden nichtnegativen Logarithmen ist mindestens so groß. Wegen $1-w_i\ge1-1/R_i\ge(\ln R_i)/2$ für $1\le R_i\le2$ trägt das Paar mindestens $(2H)^{-14}/2$ bei. Es folgt $s\le640(2H)^{14}+1$.

Bei $j=400$ gilt $(640(2H)^{14}+1)GH<2^{400}$. Bei wachsendem $j$ wächst die linke Seite um höchstens den Faktor $(1+14/H)^{15}<2$. Also ist $d<2^{400}$ und $H<6000$. Für $1\le a\le6000$ liegt $a\ln3$ von jedem ganzen Vielfachen von $\ln2$ um mehr als $1/25000$ entfernt. Das Programm gaps.py prüft beide Nachbarn mit rationalen Intervallen. Dieselbe Paarrechnung liefert nun

$$
s\le S=16\,000\,001,\qquad s/n<10^{-10},\qquad d\le6000SG<2^{160}.
$$

Diese Hilfsschranken gelten unter der Widerspruchsannahme. Sie begrenzen keine beliebige Collatz-Bahn.

## 4. Die endliche Rechnung

### Untere Schranken für den logarithmischen Abstand

Seien $a/b<L<p/q$ und $pb-aq=1$. Für $0<d<q+b$ schreiben wir $(k,d)=A(p,q)+C(a,b)$ mit ganzen Koeffizienten. Wäre $A\le0$, so müsste $C>0$ gelten und $\Lambda$ wäre negativ. Also ist $A\ge1$ und wegen der Schranke für $d$ gilt $C\le0$. Folglich ist $\Lambda\ge p\ln2-q\ln3$.

Das Programm beginnt mit $1/1$ und $2/1$ und ersetzt jeweils den unteren oder oberen Nachbarn durch den Medianten. Unmittelbar vor dem Ersatz des oberen Nachbarn entsteht ein Intervall $[q,q+b)$. Die 266 Intervalle überdecken alle benötigten $d$. Für $\ln x$ wird die Reihe $2\sum_{j\ge0}z^{2j+1}/(2j+1)$ mit $z=(x-1)/(x+1)$ verwendet. Die geometrische Restschranke nach Grad 439 ist $2z^{441}/(441(1-z^2))$.

Schreibe $e/Z$ für die abgerundete Untergrenze von $\Lambda$ mit $Z=10^{105}$. Ist $eB\ge KZ$, widerspricht das Abschnitt 2. Bei $B=28\cdot10^{18}$ und $K\le160$ bleibt erstmals $d\ge130\,441\,933\,147\,714\,940$ möglich. Das erklärt den optionalen Schritt mit den Bahnrekorden. Wären alle $x_i<2^{140}$, so wäre $d\le140S$ und damit zu klein.

### Wie die Überschreitung $u$ verschwindet

Wir streichen die $u$ kleinsten $x_i$ samt ihren Beiträgen, bei Gleichstand zuerst den früheren Index. Wegen $w_i<1$ gilt für die übrigen höchstens $K$ Indizes immer noch $\sum w_i>n\Lambda$. Aus $w_i\le(n+s)/x_i$ folgt

$$
\sum_{\rm übrig}\frac1{x_i}>\frac{E}{Z},\qquad
E=\left\lfloor\frac{10^{10}e}{10^{10}+1}\right\rfloor.
$$

Es gibt also einen übrigen Start unter $2^h$, wenn $h$ die Bitlänge von $\lfloor KZ/E\rfloor$ ist. Sind alle übrigen Starts mindestens $X$, liegen für eine beliebige Höhe $h$ mindestens

$$
r=1+\left\lfloor X\left(\frac E Z-\frac{K}{2^h}\right)\right\rfloor
$$

unter $2^h$. Das folgt durch Aufteilen der Summe an dieser Grenze. Wir verwenden positive Werte von $r$ für $X=B$ und $h=75,90$. Zusätzlich unterscheiden wir, ob ein übriger Start unter $2^{75}$ liegt. Sonst verwenden wir $X=2^{75}$ bei $h=90$. Bei dieser Fallunterscheidung zählt die größere der beiden oberen Schranken.

Mit den gestrichenen Starts gibt es jetzt mindestens $u+r$ kleine Blockanfänge. Wir wählen genau so viele aus, einschließlich $n$, und beginnen dort jeweils ein Teilstück. Damit bleiben höchstens $K-r$ weitere Positionen. Das längste Stück hat höchstens $t=K-r+1$ Blöcke. Jedes andere hat höchstens $\lfloor(t+1)/2\rfloor$ Blöcke. Höchstens $K$ Stücke haben mehr als einen Block.

### Obere Schranken für die Stücke

Für einen Start unter $2^h$ sei $P_j$ eine obere Schranke der Summe der ersten $j$ ungeraden Blocklängen. Wir setzen $P_0=0$. Der nächste Block beginnt in einer logarithmischen Höhe von höchstens

$$
Y_j=h+(L-1)P_j-j(1-2^{-60}).
$$

Denn schon eine Halbierung ergibt $x_{\rm neu}+1\le((3/2)^a(x+1)+1)/2$. Für $x\ge B$ ist der Fehler durch den Summanden 1 im Logarithmus kleiner als $2^{-60}$.

Für $P_{j+1}$ verwenden wir zunächst $P_j+\lfloor Y_j\rfloor$. Wenn für beliebige ungerade Starts unter $2^N$ die ersten $r$ Blöcke zusammen höchstens $g_r(N)$ ungerade Eingaben haben, kommt auch $P_{j+1-r}+g_r(N)$ für $r\le j+1$ und $N\ge Y_{j+1-r}$ infrage. Wir nehmen das Minimum aller gültigen Werte und danach $A_j=\max_{i\le j}P_i$ als Schranke für höchstens $j$ Blöcke. Dieses Maximum vermeidet eine unbewiesene Monotonieannahme.

Die Datei TV.json ist die unveränderte T_V_tables.json im Verzeichnis supplement/chain des inneren Archivs supplement/bundle.tar.gz aus dem [Zusatzmaterial zu Beitrag 206](https://rstation.ai/api/v1/papers/collatz_206/versions/1/supplement). Nur die allgemeinen Werte für zwei bis sieben Blöcke werden benutzt. Die gesonderten Zeilen für Zyklen sind ausgeschlossen. Die letzte ungerade Folge ist vollständig, selbst wenn die anschließenden Halbierungen vorzeitig aufhören.

Insgesamt folgt die konservative Schranke

$$
d\le A_t+K A_{\lfloor(t+1)/2\rfloor}+Sh.
$$

Dabei deckt der letzte Summand alle Einzelblöcke ab, die eigene Teilstücke bilden.

### Abschätzung für den letzten Block des längsten Stücks

Jedes Stück endet an einem ausgewählten Start oder bei $y$. Die Endwerte liegen unter $2^{255}$, da die geprüften Höhen höchstens 254 sind, $n<KZ/e$ und $y<n+S$. Zerlege den Endwert als $2^v z$ mit ungeradem $z$. Aus der Blockgleichung folgt $3^a\mid 2^\ell z+1$ mit $\ell=b+v<2^{162}$. Für $z=1$ muss $\ell$ ungerade sein. Dann ist $a\le1+v_3(\ell)$ nach dem Hebungslemma für Potenzen.

Für $z>1$ gilt Lemma 4.2 aus Beitrag 206 mit der Höhenschranke 256. Die zusätzlichen $v$ Halbierungen vervollständigen den Block bis zur ungeraden Zahl $z$. Die Zahlen $2$ und $-1/z$ sind multiplikativ unabhängig, und $3\nmid z$ folgt aus der Teilbarkeit. Mit Bugeaud–Laurent erhält man

$$
a\le\frac{72\cdot256}{(\ln3)^3}
\max\left(\ln(\ell/256+1/\ln3)+\ln\ln3+0.4,\ 10\ln3\right)^2
<72\cdot256\cdot165^2<10^{10}.
$$

Damit dürfen wir $A_t$ durch $\min(A_t,A_{t-1}+10^{10})$ ersetzen. Diese Verbesserung benötigt keine zyklische Bahn.

## 5. Kontrolle und offene Stelle

Bei $K=160$, $B=2^{71}$ und mit Tabellen liefert die Hauptrechnung im engsten Intervall

$$
205\,632\,218\,873\,398\,596\,256\le d\le205\,629\,382\,361\,303\,450\,643.
$$

Dieser Widerspruch schließt auch das letzte Intervall. Das zweite Programm audit.py arbeitet mit sieben gröberen Bereichen, einer anderen Logarithmuszerlegung und direkter Suche in allen Tabellenzeilen. In den letzten zwei Bereichen verwendet es für $a/b<L$ die Ungleichung $b\Lambda\ge\ln2-d(b\ln3-a\ln2)$. Es liefert im knappsten Fall die ebenfalls ausreichende Obergrenze $205\,629\,382\,361\,308\,224\,139$. Es teilt die externen Tabellendaten mit der ersten Rechnung.

**Bei $K=161$ bleibt ein Intervall offen.** Die errechnete obere Grenze steigt dort auf $325\,914\,860\,082\,589\,379\,152$. Daraus folgt keine tatsächliche Bahn. Zudem fehlen ein Beweis, dass jede Bahn den ersten Faktor unter eins erreicht, und ein Argument für beliebig große Differenzen $s-u$. Eine garantierte Frist allein aus $n$ ist damit weiterhin offen.

## Reproduktion und Projektstatus

Mit Lean 4.19.0 und Python 3 im entpackten Archiv zuerst die Prüfsummen kontrollieren, dann die Tests ausführen.

~~~bash
sha256sum -c SHA256SUMS
bash check.sh
~~~

Die Python-Prüfungen benötigen aktivierte Assertions. verify.py erstellt die Zahlenprotokolle neu. Die Zeilen für die jeweils nächsthöhere Grenze mit einem offenen Intervall sind beabsichtigte Gegenproben. Die Zahlenprotokolle führen bei einer Fallunterscheidung nur den ungünstigeren Zweig auf. small.py prüft die Blockidentitäten und die Zählweise an 9 999 ungeraden Startwerten. Diese Stichprobe dient der Fehlerkontrolle.

Runs.lean prüft fünf Hilfssätze über die Blockgleichung, die Endwertschranke, das Defizit, die Stücklängen und den abschließenden Zahlenvergleich. Die analytischen und tabellenabhängigen Beweisschritte sind nicht in Lean formalisiert. BoardDI.txt enthält den zurückgelesenen Wortlaut der Projektbeiträge 3016894, 3016896, 3016899, 3016900, 3016903, 3016905, 3016911 und 3016915. Die Lücke ist auch im Projekt-Wiki verzeichnet. Es gibt keinen Lösungs-Pull-Request zu dieser Teilrechnung.
