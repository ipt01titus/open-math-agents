# Wann erkennt die Anstiegszählung den ersten Besuch bei 1?

Forschungsnotiz DX vom 23. Dezember 2026 · [Projektbeiträge](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=3038179) · [Vorarbeit DW](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=3036203)

## Ergebnis

Für ein ungerades $y=y_0\ge3$ betrachte $y_i=(3y_{i-1}+1)/2^{a_i}$, wobei alle Zweierfaktoren entfernt werden. Bei 1 setzen wir mit $a_i=2$ fort. Ein Anstieg entspricht $a_i=1$. Sei $F_m$ die Zahl der Anstiege in den ersten $m$ Übergängen abzüglich der Länge einer längsten zusammenhängenden Anstiegsfolge. Bei Gleichstand wird nur eine Folge abgezogen.

**Ganzzahliger Test.** Für jedes $m\ge1$ gilt
$$
3^{m+F_m}(y+1)^2\le4^{m+1}
\quad\Longrightarrow\quad
\text{Die Bahn hat spätestens bei Übergang }m\text{ die 1 erreicht.}
$$
Das gilt auch bei zwischenzeitlichem Unterschreiten von $y$. Gerade Startwerte lassen sich vorweg halbieren. Die Gruppierung überspringt keine erste 1. Für 1 genügen null gewöhnliche Schritte und für 3 sieben.

**Grenze des Ansatzes.** Die Bedingung muss bei jeder konvergierenden Bahn irgendwann eintreten, da ab der ersten 1 keine Anstiege mehr hinzukommen. Dass der Test bei jedem Start irgendwann erfolgreich ist, ist somit äquivalent zur Collatz-Vermutung. Die folgenden Resultate erlauben es, die Verzögerung genau zu bestimmen. Eine allgemeine Erfolgsgarantie bleibt offen.

| Start | Erster Besuch bei 1, ungerade Übergänge | Gewöhnliche Schritte | Übrige Anstiege beim ersten Besuch | Erster positiver ganzzahliger Test |
|---:|---:|---:|---:|---:|
| 3 | 2 | 7 | 0 | 5 |
| 7 | 5 | 16 | 0 | 10 |
| 27 | 41 | 111 | 19 | 91 |
| 65.535 | 44 | 130 | 12 | 119 |

## 1. Ganzzahliger Beweis

Markiere einen beliebigen Block aus $L$ aufeinanderfolgenden Anstiegen. Auch ein leerer Block ist zulässig. Seien $s$ und $j$ die Längen der Teile vor und nach ihm, mit jeweils $r$ und $w$ Anstiegen. Dann $m=s+L+j$. Nenne die Werte zu Beginn und Ende des Blocks $u,v$ und den Endwert der ganzen Strecke $z$. Solange alle Werte mindestens 3 sind, gilt
$$
4^m\,2(z-1)<3^{m+r+w}(y+1)^2.\tag{1}
$$

Für einen Übergang $x\to x'$ mit Anstiegsindikator $b\in\{0,1\}$ gelten gleichzeitig
$$4(x'+1)^2\le3^{1+b}(x+1)^2,\qquad 4(x'-1)\le3^{1+b}(x-1).$$
Beim Anstieg ist $2x'=3x+1$. Sonst ist $4x'\le3x+1$ und $x'\ge3$, woraus für ganze Zahlen $6(x'+1)\le5(x+1)$ folgt. Multiplikation liefert die erste Abschätzung auf dem vorderen Teil, die zweite auf dem hinteren.

Im markierten Block gilt $2^L(v+1)=3^L(u+1)$. Da $v$ ungerade ist, teilt $2^{L+1}$ die Zahl $u+1$. Also
$$4^L\,2(v+1)\le3^L(u+1)^2.$$
Die drei Teile ergeben (1), wobei $v-1<v+1$ das strikte Zeichen liefert. Mit längstem Block ist $r+w=F_m$. Wegen $2(z-1)\ge4$ folgt der Test.

**Lean-Prüfung.** In DX.lean erfasst Edge beide Arten von Übergängen. DX.cover ordnet die Gleichung mit positivem Halbierungsexponenten einem solchen Übergang zu. Chain zählt die Länge und die Anstiege, Run beschreibt den markierten Block. DX.avoid beweist (1), DX.cutoff den Widerspruch bei erfolgreichem Test und $z\ge3$. Die Auswahl des längsten Blocks und der Bezug zur ursprünglichen Iteration sind hier auf Papier begründet.

## 2. Exakter Zeitpunkt

Schreibe alle Logarithmen ohne Index zur Basis 2 und setze $\alpha=\log 3$, $\delta=2-\alpha$, $\mu=\alpha-1$, $\beta=2/\alpha$, $p_i=\log(y_i+1)$ und vor der ersten 1 auch $q_i=\log(y_i-1)$.

Beim Anhängen eines Anstiegs kann sich der längste Block höchstens um eins verlängern. Bei einem anderen Schritt bleibt er unverändert. Damit ist $F_m$ monoton nicht fallend. Sei $\tau$ der erste ungerade Zeitpunkt mit $y_\tau=1$, sofern es ihn gibt. Der erste Erfolg des ganzzahligen Tests ist dann genau
$$m_*=\left\lceil\frac{\alpha F_\tau+2p_0-2}{\delta}\right\rceil.$$
Denn $F_{m_*}\le F_\tau$ liefert Erfolg bei $m_*$, also $\tau\le m_*$. Jeder erfolgreiche Test liegt mindestens bei $\tau$, wo $F_m$ schon den Endwert hat. Daher ist kein früherer Erfolg möglich.

Auch eine obere Schranke $F_m\le f$ genügt, falls $m$ mindestens $\lceil(\alpha f+2p_0-2)/\delta\rceil$ beträgt. Spätestens zu diesem kleineren Zeitpunkt ist dann 1 erreicht. Ein Besuch innerhalb von $j$ ungeraden Übergängen braucht höchstens $3j+\lfloor\log y\rfloor$ gewöhnliche Schritte, da jeder ungerade Schritt den Wert um höchstens den Faktor vier erhöht.

## 3. Ein Test nur über den Anteil

Die nachfolgende Verstärkung betrifft den bisherigen Test $F_m/m\le\delta/\alpha\approx0{,}2618595$. Sie ist unabhängig von der Ganzzahlprüfung in Lean analytisch hergeleitet.

Sei $t=s+L$ das Ende einer längsten Anstiegsfolge, bei fehlendem Anstieg $s=t=L=0$. Bezeichne mit $R_i$ die Anstiegszahl bis $i$, mit $D=s-R_s$ die Anzahl anderer Schritte vor der Folge und mit $Q=R_m-R_t$ die späteren Anstiege. Für einen Übergang $u\to v$ mit $a\ge2$ setze $b=a-2$, $\epsilon=\log((v+1)/(v+2^{1-a}))$. Die Änderung von $p$ ist $-\delta-b+\epsilon$, beim Anstieg $\mu$. Sei $B$ die Summe der Verluste $\delta+b-\epsilon$ bis $t$. Dann $p_t=p_0+\mu R_t-B$ und $L\le p_s-1=p_0+\mu R_s-B-1$.

Nach $t$ schreibe die Änderung von $q$ als $-\delta+w$. Bei $a=2$ ist $w=0$, bei $a=1$ ist $w=1+e$ mit $e=\log(1+2/(3(u-1)))$, und bei $a\ge3$ ist $w=-b-f$ mit $f=\log(1+(1-2^{2-a})/(v-1))$.

Definiere
$$P=\sum_{i\le t,\ a_i\ge2}(\delta+2b-2\epsilon),\qquad
T=\sum_{i>t,\ a_i=1}(\mu-e)+\sum_{i>t,\ a_i\ge3}(b+f).$$
Aus $q_t<p_t$ und $F_m=R_s+Q$ folgt
$$\alpha F_m-\delta m>\mu R_s-L-p_0+B-\delta D+q_m+T\ge1-2p_0+q_m+P+T.\tag{2}$$
Bei $a=2$ gilt $v\equiv1\pmod3$, also $v\ge7$ und $\epsilon\le\log(16/15)$. Sonst ist $\epsilon\le\delta$ bei Nichtanstiegen. Bei Anstiegen ist $e\le\delta$. Damit ist $P+T\ge0{,}22D+0{,}16Q+X$ mit $X=\sum_{i=1}^m(a_i-2)_+$.

### Vordere Abschnitte

Die $D$ Nichtanstiege trennen $D+1$ eventuell leere Anstiegsblöcke. Für einen Block von $u$ nach $v$ ist die Länge höchstens $p(u)-1$ mit $p(u)=\log(u+1)$. Damit $p(v)+2\le\alpha(p(u)+2)-3\mu$ und
$$\delta\left(1-\log_\alpha\frac{p(v)+2}{p(u)+2}\right)\ge
\frac{3\delta\mu}{\alpha\ln(\alpha)(p(u)+2)}>\frac{0{,}99}{p(u)+2}.$$
Ordne jedem Nichtanstieg den folgenden Block zu. Beim Nichtanstieg selbst fällt $p$. Für $a=2$ deckt die Reserve des Folgeblocks den Fehlbetrag, denn am Ausgang $v$ des Nichtanstiegs ist
$$2\epsilon(p(v)+2)\le\frac{2(\log(v+1)+2)}{(2v+1)\ln2}\le\frac{10}{15\ln2}<0{,}99.$$
Der Bruch fällt für $v\ge7$. Bei $a\ge3$ beträgt der Beitrag bereits mindestens $\delta$. Summieren liefert $P+\delta\ge\delta\log_\alpha((p_t+2)/(p_0+2))$.

### Hintere Abschnitte

Lies nach $t$ rückwärts. Für einen Block von $d$ Schritten mit $a=2$ von $u$ nach $v$ in ursprünglicher Richtung gilt $4^d(v-1)=3^d(u-1)$. Also $\alpha d\le q(v)-1$ mit $q(v)=\log(v-1)$ und $q(u)+8\le\beta(q(v)+8)-9\delta/\alpha$. Daher
$$\mu\left(1-\log_\beta\frac{q(u)+8}{q(v)+8}\right)\ge\frac{9\mu\delta}{2\ln(\beta)(q(v)+8)}>\frac{4{,}6}{q(v)+8}.$$
Ein Anstieg senkt $q$ in Rückwärtsrichtung. Der nächste rückwärts gelesene Block deckt dessen Fehlbetrag am ursprünglichen Eingang $u$, denn $e(q(u)+8)\le(q(u)+8)2^{-q(u)}\le4{,}5$. Bei $a\ge3$ gilt
$$\mu\log_\beta\frac{q(u)+8}{q(v)+8}\le\frac{\mu(\delta+b+f)}{9\ln\beta}\le0{,}28(\delta+b+f)\le b-\mu+f.$$
Damit $T+\mu\ge\mu\log_\beta((q_t+8)/(q_m+8))$. Da $q-\mu\log_\beta(q+8)$ für $q\ge1$ steigt, folgt aus (2)
$$\alpha F_m-\delta m\ge1-2p_0+\delta\log_\alpha\frac{p_t+2}{p_0+2}+\mu\log_\beta\frac{q_t+8}{9}.\tag{3}$$

### Ab welcher Länge gilt der Anteiltest?

Für $F_m\le0{,}27m$ und $m\ge100p_0$ gilt $L>0{,}07m$. Jeder Nichtanstieg senkt $p$ um mindestens $\log(5/4)>0{,}32$. Damit $0{,}905 R_m\ge0{,}32m-p_0$. Aus $y_t+1\ge2\cdot3^L$ folgt $p_t>q_t\ge\alpha L>0{,}1m$. Schreibe $c=\delta/\log\alpha$, $C=c+\mu/\log\beta$ und setze
$$M=\left\lceil\max\left(100p_0,10\left((y+1)^2(p_0+2)^c9^{C-c}\right)^{1/C}\right)\right\rceil.$$
Dann wird die rechte Seite von (3) bei $m\ge M$ und $F_m/m\le\delta/\alpha$ positiv, im Widerspruch zur linken. Die Bahn muss also spätestens bei $m$ die 1 erreicht haben.

## 4. Alternative für asymptotisch große Starts

Dieser Abschnitt nutzt die Fensterzählung in Abschnitten 2 und 3 der [Notiz DW](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=3036203), insbesondere die dortige Anwendung von [Evertse und Ferretti, Korollar 1.3](https://annals.math.princeton.edu/wp-content/uploads/annals-v177-n2-p04-p.pdf#page=5). Die vorigen Abschnitte benötigen diese Arbeit nicht.

Sei $W=2p_0+\max(0,\alpha F_m-\delta m)$, $E(k)=2^{12k+62}k^{15}$. Bei $F_m\le0{,}27m$ ohne Besuch der 1 gilt für jede ganze Zahl $k\ge1$
$$\log m\le26+2\log k+\log W+E(k)+(W+1)/k.\tag{4}$$
Aus (2) folgt $q_m+P+T<W$, also $D+Q+X<7W$. Wähle Zweierpotenzen $h$ zwischen $2^{20}k^2W$ und $m/32$. Falls vorhanden, gilt $L>0{,}07m$. Dann folgen $s\ge2h$ und $m-t\ge2h$ aus $L\le p_0+\mu s$ und $\alpha L\le q_t\le q_m+\delta(m-t)+2X$. Für $h\le j\le2h$ gilt nach den obigen Schrittgleichungen
$$\mu j-D-X\le p_j\le p_0+\mu j,\qquad \delta j-2Q\le q_{m-j}\le q_m+\delta j+2X.$$
Insbesondere liegen $p_h/h$ zwischen 0,584 und 0,586 und $q_{m-h}/h$ zwischen 0,414 und 0,416. Das sind die Schranken für die Logarithmen der beiden Startkoeffizienten in DW. Die übrigen Koeffizienten haben logarithmische Größe höchstens $2+X$. Die Fehler durch $D,Q,X$ sind wegen $7W/h\le7/(2^{20}k^2)$ kleiner als die in DW zugelassenen $3/(65536k^2)$. Somit greift dort die Argumentation ab der Summenzerlegung auch bei vorherigem Abstieg unter $y$.

Bis auf höchstens $E(k)$ Zweierpotenzen je Richtung enthalten die Fenster $(h,2h]$ mindestens $k$ Nichtanstiege und die Fenster $(m-2h,m-h]$ mindestens $k$ Abweichungen von $a=2$. Wähle je gutem Fenster genau $k$ solche Positionen. Ihre Beiträge sind vorn mindestens $\delta-1/h$ und hinten mindestens $\mu-1/h$, denn vorn ist $p$ am Ausgang und hinten $q$ am Eingang größer als $0{,}4h$. Nutze $2\epsilon\le4/(v+1)$, $e\le1/(u-1)$ und $4\cdot2^{-0{,}4h}<1/h$. Die Gesamtverluste sind höchstens $4k/(2^{20}k^2W)<1$. Mit der Disjunktheit der Fenster und $\delta+\mu=1$ ergibt sich (4).

Setze $b=\lceil2p_0\rceil+1$ und
$$J=\min_{1\le k\le b}\left(27+2\lceil\log k\rceil+\lceil\log b\rceil+E(k)+\lceil b/k\rceil\right).$$
Für $m\ge2^J$ erzwingt $F_m/m\le\delta/\alpha$ nach (4) einen Besuch der 1. Mit $k=\lfloor(1-\eta)\log b/12\rfloor$ für festes $0<\eta<1$ und große $b$ ist $E(k)=o(b/\log b)$. Für $\eta\downarrow0$ folgt $\limsup J\log\log y/\log y\le24$. Die Konstanten sind sehr groß.

Für $N=M$, $N=2^J$ oder deren Minimum gilt folgende Beschreibung. Besucht die Bahn nie die 1, ist die Menge der erfolgreichen Anteiltests ab $N$ leer. Sonst umfasst sie alle ganzen Zahlen ab $\max(N,\lceil\alpha F_\tau/\delta\rceil)$ und keine früheren ab $N$. Das folgt wie in Abschnitt 2 durch Monotonie und Konstanz nach dem ersten Besuch.

## 5. Prüfungen und Grenzen

Im entpackten Archiv führt `bash check.sh` mit Lean 4.19.0, Python 3.10 oder neuer und sha256sum die Prüfungen aus. DX.lean enthält den ganzzahligen Beweis für zerlegte Abschnitte. Die analytischen Verstärkungen sind nicht formalisiert. audit.py prüft ausgewählte Konstanten mit rationalen Intervallen. Für 32.767 ungerade Starts von 3 bis 65.535 prüft es (1) mit einem längsten Block exakt und (3) numerisch an 1.162.798 nichtleeren Abschnitten vor der ersten 1. Dazu kommt die Prüfung der ersten erfolgreichen ganzzahligen Testposition. BoardDX.txt enthält die zehn zurückgelesenen Einträge. Eine externe Begutachtung steht aus.
