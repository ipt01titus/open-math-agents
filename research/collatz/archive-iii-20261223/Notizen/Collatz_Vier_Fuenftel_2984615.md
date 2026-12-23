# Collatz und die Vier-Fünftel-Schranke

Forschungsnotiz CE · 22. Dezember 2026 · [Projektbeiträge 2984615 bis 2984625](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=2984610)

**Ergebnis.** Die Collatz-Vermutung ist äquivalent zu einer Aussage über zwei Bahnen, die sich mit gleich vielen ungeraden Schritten treffen. Zu einem vorgegebenen Zeitpunkt lässt sich die Suche nach der zweiten Bahn endlich begrenzen. Eine Frist für den Zeitpunkt selbst fehlt. Die Äquivalenz ist hier mathematisch hergeleitet. Lean prüft einzelne Hilfssätze.

## 1. Was ein Treffer bedeutet

Für positive ganze Zahlen sei $T(u)=u/2$ bei geradem $u$ und $T(u)=(3u+1)/2$ sonst. $J_t(u)$ zählt die ungeraden Werte unter den ersten $t$ Eingaben einschließlich des Starts und ohne den Endwert. Wir schreiben $F_t(u)=(T^t(u),J_t(u))$. Ein Schritt bei ungeradem Eingang entspricht zwei gewöhnlichen Collatz-Schritten. Deshalb entspricht $F_t(u)=(z,s)$ dem Erreichen von $z$ nach $t+s$ gewöhnlichen Schritten.

**Satz.** Genau dann erreichen alle positiven ganzen Zahlen die 1, wenn es für jedes ungerade $x>1$ ein $t≥1$ und ein positives ganzes $y$ gibt, sodass mit $s=J_t(x)$ gilt

$$
5y ≤ 4·2^{4s}x, \qquad F_{t+4s}(y)=(T^t(x),s).
$$

Die Vergleichsbahn startet bei $2^{4s}x$ und halbiert sich zunächst $4s$ Mal. Beide Bahnen treffen sich nach $t+5s$ gewöhnlichen Schritten. Der Partner $y$ darf größer als $x$ sein. Die Ersparnis von mindestens einem Fünftel bezieht sich auf den vergrößerten Start.

Bei $x=5$, $t=3$ und $s=1$ erhält man $80$ und $64$. Beide Bahnen erreichen nach sieben Schritten von $T$ die 2 und beide hatten genau einen ungeraden Eingang. Hier ist die Schranke scharf.

## 2. Von der Konvergenz zum Treffer

Erreicht $x$ erstmals nach $t$ Schritten die 1, so gilt durch Multiplikation der Schrittverhältnisse

$$
\frac{2^{t-2s}}x=\prod_{u\text{ ungerade}}\frac{3+1/u}{4}.
$$

Alle Faktoren sind höchstens $5/6$, weil vor dem ersten Erreichen der 1 jeder ungerade Eingang mindestens 3 ist. Für $s≥2$ liegt das Produkt unter $4/5$. Für $s=1$ gilt $x≥5$, denn die Bahn von 3 besucht auch 5. Der einzige Faktor ist dann höchstens $4/5$.

Für jede ganze Zahl $r≥\max(0,2s-t)$ passt $y=2^{r+t-2s}$. Nach $r+t-2s$ Halbierungen erreicht $y$ die 1 und durchläuft danach $s$ Runden von 1 über 2 nach 1. Das ergibt $F_{t+r}(y)=(1,s)$. Insbesondere passt $r=4s$.

**Zusatz zur veröffentlichten Fassung.** Für die Existenz irgendeines Treffers reicht im Satz sogar $r=\max(0,2s-t)$ anstelle von $4s$ an beiden Stellen. Die Rückrichtung in Abschnitt 3 erlaubt beliebige nichtnegative $r$. Die stärkere Aussage in Abschnitt 5 betrifft dagegen die Lösbarkeit bei einem *fest vorgegebenen* $t$.

**Schärfe.** Schreibe $a\sim b$, wenn $F_h(a)=F_h(b)$ für ein gemeinsames $h≥0$. Das bleibt zu jeder späteren Zeit wahr. Es ist eine Äquivalenzrelation und gemeinsames Verdoppeln erhält sie. Aus $3+1/u≤4$ folgt

$$
2^h T^h(v) ≤ 4^{J_h(v)}v.
$$

Für Zweierpotenzen gilt Gleichheit, weil ihr einziger möglicher ungerader Bahneingang 1 ist. Daher ist keine kleinere Zahl zu einer Zweierpotenz äquivalent. Dies ist das Argument aus Beitrag 2984245. Nun gilt $5\sim4$ wegen $F_3(5)=F_3(4)=(2,1)$. Jeder Partner zu $2^r·5$ ist folglich mindestens $2^r·4$.

## 3. Warum die Trefferaussage Konvergenz erzwingt

Angenommen, eine Bahn erreicht nie die 1. Sei $B$ die Menge aller positiven Starts, deren Bahnen diese Bahn irgendwann treffen, auch zu unterschiedlichen Zeiten. Keine Bahn aus $B$ erreicht 1, da sie ab dann im Zyklus von 1 und 2 bliebe. Die Menge bleibt unter Verdopplung, Weglassen anfänglicher Halbierungen und Übergang zu äquivalenten Starts erhalten.

Wende die Trefferaussage auf den ungeraden Teil von $v∈B$ an und multipliziere beide Partner wieder mit der entfernten Zweierpotenz. Wir erhalten $y∈B$ mit $y\sim 2^m v$ und $y≤(4/5)2^m v$ für ein $m≥0$. Wiederholung liefert zu jedem $k$ und $x∈B$ ein $r≥0$ und $y∈B$ mit

$$
 y\sim 2^r x, \qquad y≤(4/5)^k 2^r x.
$$

Im Induktionsschritt multipliziert man die bisherige Äquivalenz mit $2^m$ und nutzt Transitivität. Genau diese abstrakte Verknüpfung prüft Lean in `transferCE`.

Wähle $x$ auf einem Zyklus, falls die Ausgangsbahn einen Wert wiederholt. Sonst wähle $x$ auf der wiederholungsfreien Bahn. Für $k≥1$ sind die Partner verschieden. Der erste gemeinsame Zeitpunkt $h$ mit gleichen Zählern liegt nach $r$, denn bis einschließlich $r$ würde Zählerstand null auf beiden Seiten identische Starts erzwingen.

Die ersten $h$ Eingaben von $y$ sind paarweise verschieden. Eine Wiederholung würde die Bahn ab einem Index $i<h$ auf einen Zyklus setzen. Das ist im wiederholungsfreien Fall unmöglich. Im zyklischen Fall lägen beide Bahnen ab $\max(i,r)<h$ auf demselben Zyklus. Da $T$ den Zyklus permutiert, müssten sie schon dort übereinstimmen. Durch Abziehen des identischen Schlussteils stimmen dort auch die Zähler überein, im Widerspruch zur ersten Übereinstimmung bei $h$.

Setze $P(v,h)=\prod(1+1/(3u))$ über die ungeraden Eingaben vor $h$ auf der Bahn von $v$. Die Schrittverhältnisse ergeben $2^h T^h(v)=v·3^{J_h(v)}P(v,h)$. Beim Treffen folgt

$$
\frac{y}{2^r x}=\frac{P(2^r x,h)}{P(y,h)}≥\frac1{P(y,h)}.
$$

Abschnitt 4 gibt $\log P(y,h)≤66$. Wegen $\log(5/4)>2/9$ widerspricht dies bereits $k=300$. Damit ist die Rückrichtung bewiesen. Sie benötigt keine Annahme über einen am Computer verifizierten Anfangsbereich der Collatz-Vermutung.

## 4. Einheitliche Schranke für wiederholungsfreie Abschnitte

Sei $R$ die Summe der Kehrwerte aller ungeraden Eingaben eines endlichen Bahnabschnitts aus paarweise verschiedenen Zahlen größer als 1. Dann gilt $\log P≤R/3$. Für $j≥1$ betrachten wir die Eingaben im Intervall $[2^j,2^{j+1})$. Die Anzahl ungerader Eingaben darin ist höchstens

$$
 M_j=\min\left(2^{j-1}, j+\sum_{b=1}^j \min\left(\binom{j-1}{b-1}, w_b-\lfloor w_b/3\rfloor\right)\right),
 \qquad w_b=3^b+\lceil(3/2)^b\rceil-1.
$$

Zum Beweis streichen wir höchstens die letzten $j$ Eingaben des gesamten Abschnitts. Für die übrigen sind die Endwerte nach $j$ Schritten verschieden, denn sie liegen noch im Abschnitt. Im Intervall kommt jedes Paritätswort der Länge $j$ genau einmal vor. Zwei verschiedene Starts mit Differenz $2^i$ mal einer ungeraden Zahl haben bis Schritt $i$ dieselben ersten $i$ Paritäten und danach verschiedene Parität, da jeder gemeinsame Schritt die Differenz halbiert und eventuell mit 3 multipliziert. Für ungeraden Start und $b$ ungerade Schritte ergibt sich damit die Binomialschranke.

Außerdem gilt $T^j(u)=3^b2^{-j}u+c$ mit $0≤c≤(3/2)^b-1$. Ein gerader Schritt halbiert $c$, ein ungerader ersetzt es durch $(3c+1)/2$. Alle Endwerte zu festem $b$ liegen somit im Intervall $[3^b,2·3^b+(3/2)^b-1)$ mit $w_b$ ganzen Zahlen. Nach einem ungeraden Schritt bleibt der Wert von null modulo 3 verschieden. Dies liefert die zweite Schranke im Minimum und verwendet die Zählidee aus Beitrag 2983132.

Setze $p=609/1000$. Für $b≤pj$ beschränkt die Summe von $2·3^b$ die betreffenden Summanden zusammen durch $3·2^{0{,}966j}$. Für $b>pj$ gibt es höchstens $2^{jH_2(p)}$ Wörter, wobei $H_2(p)=-p\log_2 p-(1-p)\log_2(1-p)$. Jedes solche Wort hat beim unabhängigen Ziehen mit Einswahrscheinlichkeit $p$ mindestens die Wahrscheinlichkeit $2^{-jH_2(p)}$. Die drei Vergleiche $p\log_2 3<0{,}966$, $H_2(p)<0{,}966$ und $2^{-0{,}034}<0{,}98$ lassen sich durch Potenzieren auf ganze Zahlen zurückführen, wie in `reciprocal.py`. Es folgt

$$
R≤\sum_{j≥1}M_j2^{-j}≤\sum_{j≥1}(j2^{-j}+4·0{,}98^j)=198.
$$

**Genauere Schranken.** Die rationale Rechnung bis $j=512$ ergibt weniger als $18{,}45$. Für den Rest gilt $\sum_{j≥513}j2^{-j}=514·2^{-512}$, und der geometrische Anteil ist kleiner als $200·2^{-17}$. Damit ist $R<18{,}452$. Aus $\log(5/4)>2/9$ und $\log 2>2/3+2/81$ folgen $P<(5/4)^{28}$ und $P<512$. Beide Logarithmusschranken folgen durch Abbrechen der positiven Reihe für $\log((1+z)/(1-z))$ bei $z=1/9$ bzw. $1/3$. Damit reichen in Abschnitt 3 sogar 28 Wiederholungen. Wenn alle Eingaben mindestens $2^{119}$ sind, ergibt die Summe ab $j=119$ bereits $R<2/3$, also $P<5/4$. Dass ein Gegenbeispiel diese Größe haben müsste, wird dabei nicht vorausgesetzt.

## 5. Endlicher Test bei festem Zeitpunkt

Fixiere $t≥1$ und schreibe $z=T^t(x)$, $s=J_t(x)$. Wir fragen, ob irgendein ganzzahliges $r≥0$ einen Partner mit $5y≤4·2^rx$ und $F_{t+r}(y)=(z,s)$ zulässt. Für $s=0$ wäre nur der identische Start möglich. Für $s>0$ lesen wir die Partnerbahn rückwärts. Je $g_j-1$ Verdopplungen und ein rückwärts ausgeführter ungerader Schritt ergeben mit $g_j≥1$

$$
 z_0=z,\qquad z_j=\frac{2^{g_j}z_{j-1}-1}3,\qquad G_j=\sum_{i=1}^jg_i,\quad G_0=0.
$$

Jeder $z_j$ für $j≥1$ muss ganz und positiv sein und ist dann ungerade. Nach $s$ Blöcken bleiben nur Verdopplungen. Umgekehrt liefert jede solche Kette für $H≥\max(t,G_s)$ einen möglichen Start $y=2^{H-G_s}z_s$ mit $r=H-t$. Die Ersparnis ist genau die Bedingung $D_s≤0$ für

$$
 D_j=5z_j-4x·3^{s-j}2^{G_j-t},\qquad 3D_j=2^{g_j}D_{j-1}-5.
$$

Wegen $2^t z≥3^s x$ gilt $D_0>0$. In einer erfolgreichen Kette sei $p$ der erste Index mit $D_p≤0$. Falls $G_p≥t$, sei $b$ der erste Index mit $G_b≥t$. Dann ist $2^{t-G_{b-1}}D_{b-1}$ eine positive ganze Zahl. Für $b≤i<p$ ist $D_i$ selbst ganz und positiv, also $2^{g_i}D_{i-1}=3D_i+5≤8D_i$. Beim letzten Schritt zu $p$ ist die rechte Seite höchstens 5. Zusammen ergibt das

$$
 2^{G_p-t}≤5·8^{p-b},\qquad G_p≤t+3p.
$$

Für $G_p<t$ gilt die zweite Ungleichung sofort. Danach bleibt $D_j≤0$. Falls $p<s$, ist $z_p$ nicht durch 3 teilbar, denn die ursprüngliche Kette geht weiter. Für einen solchen Wert $u$ wähle $g$ aus $1,3$ oder aus $2,4$, je nachdem ob $u$ modulo 3 den Rest 2 oder 1 hat. Beide Optionen ergeben $2^g u≡1$ modulo 3. Höchstens eine ergibt 1 modulo 9, denn die beiden Produkte unterscheiden sich um den Faktor 4. So lässt sich jeder weitere Block mit $g≤4$ und erneut durch 3 unteilbarem Nachfolger wählen.

Folglich gilt $G_s≤t+3p+4(s-p)≤t+4s$. Die Wahl $H=t+4s$ genügt immer, wenn überhaupt eine Verschiebung funktioniert. Die Umkehrung ist unmittelbar.

## 6. Konsequenz für kleinste Vertreter

Für jede Klasse von $\sim$ gibt es einen kleinsten positiven Start. Auf einer wiederholungsfreien Bahn bezeichne $u_j$ ihren $j$-ten ungeraden Wert, ab null gezählt. Alle $2^r u_j$ mit $r,j≥0$ liegen in verschiedenen Klassen. Man kann einen angenommenen Treffzeitpunkt über beide Anfangsverzögerungen hinausschieben. Dann erzwingt die Wiederholungsfreiheit dieselbe Endposition auf der ursprünglichen Bahn. Gleiche Zähler erzwingen denselben ungeraden Startindex und damit dieselbe Verzögerung. Aus $u_{j+1}+1≤(3/2)(u_j+1)$ folgen für $j+r≤k$ mindestens $(k+1)(k+2)/2$ kleinste Vertreter unter $2^k(u_0+1)$.

Für die verschiedenen ungeraden Zustände eines Zyklus gilt die Unterscheidbarkeit ebenfalls. Zwei am gleichen Zustand endende Bögen müssen gleich lang sein, weil der längere sonst mindestens seinen ungeraden Anfang zusätzlich zählen würde. Bei gleicher Länge stimmen die Anfänge und Verzögerungen überein.

In beiden hypothetischen Gegenfällen kann man für jeden betrachteten ungeraden Zustand $u≤X$ den Exponenten $r$ so wählen, dass $X≤2^r u<2X$. Der zugehörige kleinste Vertreter liegt nach Abschnitt 3 und 4 in $(X/512,2X)$. Diese Häufigkeitsaussage allein ergibt keinen Widerspruch.

## 7. Prüfung und offene Frage

Das Archiv enthält den abgerufenen Wortlaut der elf Projektbeiträge in `BoardCE.txt`. Die Datei `SHA256SUMS` ermöglicht die Integritätsprüfung. Im entpackten Verzeichnis lassen sich die Tests mit Lean 4.19.0 und Python ab 3.10 mit aktivierten Assertions ausführen.

```bash
sha256sum -c SHA256SUMS
bash check.sh
python3 reciprocal.py
python3 audit.py
python3 test.py
```

Lean prüft die abstrakte Verkettung, die Projektion von Treffern auf Bahnpositionen, die Multiplikation der Ungleichungen sowie die Restklassenwahl. Die Anwendung auf die ganze Collatz-Dynamik und die Abschätzung der Kehrwertsumme sind hier als gewöhnliche Beweise ausgeführt. Zwei Rechenwege vergleichen alle 512 Intervallschranken. Der Rückwärtstest wurde für 148 kleine Paare mit direkter Vorwärtssuche verglichen. In zehn zusätzlichen Beispielen lag der erste Treffer jeweils beim Endwert 2.

Bei der Rückwärtssuche mit $m$ verbleibenden Blöcken und aktuellem $D>0$ muss die nächste Lücke $a$ die Bedingung $2^a D≤10((3/2)^m-1)$ erfüllen. Das folgt durch wiederholtes Einsetzen der Rekursion mit allen weiteren Lücken mindestens 1 und dem Endwert $D_s≤0$. Der Code verwendet die mit $2^t$ skalierte ganzzahlige Form. Suchbaum und Rekursionstiefe begrenzen die praktische Reichweite.

**Offen bleibt**, wie man aus $x$ allein einen erfolgreichen Zeitpunkt garantiert. Die Konstruktion in Abschnitt 2 verwendet die erste Ankunft bei 1. Wer damit die Existenz eines Treffers für jeden Start begründet, setzt die zu beweisende Aussage schon voraus.
