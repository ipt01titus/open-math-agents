# Collatz · Wie selten ist ein kleiner Zeitversatz?

20. Dezember 2026 · [Projektbeiträge ab Nr. 2939073](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=2938733) · [Vorarbeit zum Zeitversatz](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=2936636) · [Vorarbeit zur Partnerzeit](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=2934618)

## Ergebnis und Bedeutung

Ein kleiner positiver Start $y$ kann die Bahn eines größeren Starts $x$ treffen, obwohl die beiden Bahnen dafür verschiedene Schrittzahlen benötigen. Wir untersuchen die Differenz dieser Schrittzahlen. Voraussetzung ist, dass der Treffpunkt auf der Bahn von $x$ noch in der ersten Anstiegsphase liegt.

Sei $C$ die gewöhnliche Collatz-Abbildung. Sie halbiert gerade Eingaben und ersetzt ungerade Eingaben durch ihr Dreifaches plus eins. Für einen Zuschlag $D\ge0$ enthalte $E(D)$ genau diejenigen positiven ganzen Exponenten $k$, für die **mindestens eine** Wahl natürlicher $x,m,i,j,y$ existiert mit

$$
\begin{gathered}
3^k\mid x,\quad 2^m\mid x+1,\quad 0<y<x,\quad 0\le i<2m,\\
C^i(x)=C^j(y),\qquad j-i\le k\log_2 6+D.
\end{gathered}
$$

Weitere Dreierfaktoren in $x$ sind erlaubt. Die Grundschranke $j-i\ge k\log_2 6$ stammt aus Thin.delayAV. Der Zeitversatz kann somit ohne Informationsverlust als natürliche Differenz behandelt werden. Für $D=4N$ lautet der Vergleich im Lean-Code $2^{j-i}\le6^k2^{4N}$.

**Satz.** Für jeden festen Zuschlag $D$ hat die Menge $E(D)$ obere Banach-Dichte null. Das bedeutet

$$\lim_{L\to\infty}\ \sup_{u\ge0}
\frac{\#(E(D)\cap[u,u+L])}{L+1}=0.$$

Hier und im Folgenden sind die Intervallgrenzen ganzzahlig. Der Satz gilt unabhängig davon, ob alle positiven Collatz-Bahnen die 1 erreichen. Die Lage des Intervalls darf sich beliebig mit seiner Länge ändern.

**Was sich gegenüber der Vorarbeit ändert.** Bisher war eine allgemeine Endlichkeitsaussage für den Zeitversatz an eine Bedingung über kleine Hilfsbahnen geknüpft. Die neue Dichteaussage bleibt sogar dann gültig, wenn eine solche Bahn gegen unendlich läuft und die Summe ihrer Kehrwerte endlich ist. Die frühere unbedingte Endlichkeitsaussage zur Partnerzeit allein beschränkte $j$ und erfasste daher nicht alle Paare mit kleinem $j-i$.

Die Aussage zählt Exponenten. Sie liefert keine Häufigkeit für Startwerte $x$. Eine unendliche, sehr dünne Menge von Ausnahmen ist weiterhin möglich.

## Die formal geprüfte Zählschranke

Seien $N\ge0$, $M=2^N$ und $B,S\ge1$, $Q\ge0$ ganze Zahlen mit

$$SM\le(4/3)^Q,\qquad
S\left|\frac{2^a}{3^b}-1\right|\ge2\quad(a\in\mathbb Z,\ 1\le b\le B).$$

Dann gilt für alle $u,L\ge0$

$$\boxed{\#(E(4N)\cap[u,u+L])\le
 M\left(3M Q\,3^Q + SM+\left\lfloor L/B\right\rfloor\right).}$$

Thin.windowAZ liefert eine Liste genau dieser Exponenten mit höchstens der angegebenen Länge. Ein Exponent darf mehrere Codes haben. Entscheidend ist, dass ein einzelner Code nur einen Exponenten bezeichnen kann. Die Struktur Thin.GridAZ formuliert die beiden Voraussetzungen mit natürlichen Zahlen und gekreuzten Produkten.

Eine elementare Wahl ist $S=2\cdot3^B$ und $Q=3(1+2B+N)$. Für nichtnegative $a$ gilt $2^a\ne3^b$, also beträgt der Abstand der ganzen Zahlen mindestens eins. Negative $a$ liefern direkt einen ausreichend großen Abstand. Die erste Bedingung folgt aus $(4/3)^3>2$ und $3^B\le2^{2B}$. Diese Wahl wird in Thin.basicAZ geprüft.

Für eine vorgegebene ganze Zahl $R\ge1$ wähle $B=2RM$. Dann ist der von $L$ abhängige Summand höchstens $L/(2R)$. Sobald $L\ge 2RM(3M Q3^Q+SM)$, gilt für die gesamte Anzahl die Schranke $L/R$. Dies ist genau die ganzzahlige Aussage Thin.densityAZ. Für beliebiges festes $D$ genügt $N=\lceil D/4\rceil$. Bereits die elementare Wahl $B=\lfloor(\ln L)/10\rfloor$ liefert für große $L$ die gleichmäßige Abschätzung $O_D(L/\ln L)$.

## Beweisidee und technische Schritte

### 1. Den gemeinsamen Treffpunkt zurückverfolgen

Schreibe $x=3^k T$ und $V_r=C^{2r}(x)=(3/2)^r(x+1)-1$ für $0\le r\le m$. Setze $R_0=\lfloor i/2\rfloor+1$ und verlängere beide Wege bis $V_{R_0}$. Die Differenz $j-i$ bleibt erhalten. Der verkürzte Schritt $F$ halbiert eine gerade Eingabe und sendet eine ungerade Eingabe auf $(3z+1)/2$. Die Umkehrschritte sind Verdopplungen mit Kosten 1 und ganzzahlige Schritte $z\mapsto(2z-1)/3$ mit Kosten 2.

Bei der Rückwärtsrechnung von $V_{R_0}$ steht nach $d$ Verdopplungen und $R_0-r$ Divisionen ein Wert $2^d V_r+c$ mit $0\le c<2^d$. Bei einer Verdopplung wird $c$ durch $2c$ ersetzt. Bei einer Division entsteht $c'$ mit $3c'+1=2c+2^d$. Für $r>0$ ist der Wert mindestens $x$. Nach der letzten dieser Divisionen steht $2^d x+c$.

Wie in der Vorarbeit trennen wir auf dem weiteren Rückweg die $k$ Dreierfaktoren ab. Nach $h$ weiteren verkürzten Rückwärtsschritten mit $w\le k$ Divisionen steht $2^{d+h}3^{k-w}T+v$. Der Rest $v$ erfüllt $F^h(v)=c$ mit genau $w$ ungeraden Eingaben. Für $w>0$ ist $v>0$ und $3^w v\le2^h c<2^{d+h}$. Somit ist der Hauptterm mindestens $x$, auch im unmittelbaren Fall $w=0$. Vor dem kleineren Start sind also mehr als $k$ weitere Divisionen nötig.

Wir betrachten den Schnitt vor Division $k+1$. Schreibe $p=h+d$, $z_n=F^n(v)$ und $a_n$ für die Zahl ungerader Eingaben unter den ersten $n$ verkürzten Schritten von $v$. Am Schnitt ist $a_h=k$ und $z_h=c$. Sind auf dem fehlenden Stück vom Partner zum Schnitt noch $s$ ungerade Eingaben nötig, so gelten

$$p+k+2s\le j-i,\qquad 2^{p+s}<3^{k+s}.$$

Die erste Ungleichung zählt Schritte. Für die zweite wächst der um eins erhöhte Wert pro ungeradem verkürzten Schritt um den Faktor $3/2$ und bei geradem Schritt höchstens um den Faktor 1. Benutze $y+1\le x$ und den Schnittwert $2^p T+v$.

Setze $P_n=2^n z_n/3^{a_n}$ und $A=2^p/3^k$. Die Folge $P_n$ ist monoton wachsend im nichtstrengen Sinn. Wegen $A<(3/2)^s$, $A4^s\le2^{4N}$ und $(3/2)^3<4$ folgt

$$1\le v\le P_h<A<M.$$

### 2. Die zusätzliche Kontrolle des Restes

Sei $q$ die Zahl ungerader Eingaben in den ersten $d$ verkürzten Schritten ab $c$. Der entscheidende neue Schritt ist

$$\boxed{(2^d-c)4^q\le2^d3^q.}$$

Bei der Verdopplung von $c$ wird $d$ um eins erhöht. Der relative Abstand zu $2^d$ bleibt gleich, ebenso $q$. Bei einer Division mit $d>0$ bleibt die Invariante $c+1<2^d$ erhalten. Für $b=2^d-c$ gilt $b'=(2b+1)/3$. Da $b>1$ und $b\equiv1\pmod3$, gilt $b\ge4$ und deshalb $4b'\le3b$. Der Fall $d=0$ ist unmittelbar.

Die neue Anzahl ungerader Eingaben erhöht sich um höchstens eins. Denn $F(c')=c+2^{d-1}$, und die nächsten $d-1$ Paritäten hängen nur vom Rest modulo $2^{d-1}$ ab. Dies ist Thin.seedAX aus der Vorarbeit. Induktion über die Rückwärtsschritte ergibt die Behauptung in Thin.twiceAZ und Thin.thirdAZ.

### 3. Zwei Zählverfahren

**Fall $q<Q$.** Es gelten $a_p=k+q$ und $z_p<3^q$, letzteres durch die frühere Ziffernschranke Thin.digitsAX für $c<2^d$. Verwende die ganze Zahl

$$H=\left\lfloor 3\cdot 2^p z_p/3^k\right\rfloor<3M3^Q.$$

Für festes $v,q$ wächst $H$ streng zwischen Schnitten mit wachsenden $k$. Denn im Zwischenstück der Länge $t$ liegen $b>0$ ungerade Eingaben. Schon die erste liefert $3\cdot 2^t z_{p+t}\ge 3^b(3z_p+1)$. Der Zuwachs vor dem Abrunden ist deshalb mindestens $A\ge1$. Dies ist die frühere Rangrechnung Thin.jumpAX. Pro $v$ genügen $3M Q3^Q$ Codes für $(q,H)$.

**Fall $q\ge Q$.** Die neue Ungleichung liefert

$$0<A-P_h=A\frac{2^d-c}{2^d}\le A(3/4)^q<1/S.$$

Für $r=\lfloor S P_h\rfloor$ gilt damit $r\le SA<r+2$ und $0\le r<SM$. Für zwei Exponenten $k<\ell\le k+B$ mit demselben $v$ können die Werte $r$ nicht gleich sein. Mit dem zweiten Wert $A'=2^{p'}/3^\ell$ ergibt sich nämlich

$$S|A'-A|=SA\left|\frac{2^{p'-p}}{3^{\ell-k}}-1\right|\ge2.$$

Zugleich nimmt $r$ mit $k$ nicht ab, da $a_h=k$ und $P_h$ monoton ist. Daher trennt die einzige Zahl

$$r+\lfloor(k-u)/B\rfloor$$

alle Exponenten desselben Hilfsstarts im zweiten Fall. Liegen zwei Exponenten in verschiedenen Blöcken, wächst der zweite Summand. Im selben Block wächst der erste streng. Es genügen $SM+\lfloor L/B\rfloor$ Codes pro $v$. Addition beider Fälle und Multiplikation mit $M$ liefern den Satz.

**Weitere Folgerung.** Bei festem $B,N$ enthält jedes hinreichend weit rechts gelegene Intervall der Breite $B$ höchstens $M-1$ Ausnahmen. Der erste Fall hat insgesamt nur endlich viele Codes. Im zweiten kann der beschränkte ganzzahlige Wert $r$ je Hilfsstart nur endlich oft wachsen. Nach der letzten Änderung kann jeder der $M-1$ positiven Hilfsstarts höchstens einen Treffer pro Intervall erklären. Diese Folgerung ist eine mathematische Ableitung außerhalb von Lean und nennt keine letzte Änderungsstelle.

## Verschärfung mit einer Literaturabschätzung

Dieser Abschnitt ist außerhalb von Lean hergeleitet. Die formale Dichteaussage oben benötigt keine Literaturabschätzung.

Nach der von Lukas Spiegelhofer in seiner [Habilitationsschrift, S. 102](https://www.unileoben.ac.at/fileadmin/shares/mathstat/personal/spiegelhofer/files/Spiegelhofer_Habilitationsschrift2.pdf#page=102) angegebenen Schranke von G. Rhin für das Irrationalitätsmaß von $\alpha=\log_2 3$ gilt $\mu(\alpha)\le8{,}616$. Wähle den größeren Exponenten 9. Dann gibt es ein $c_0>0$ mit $|a-b\alpha|\ge c_0 b^{-8}$ für alle ganzen $a$ und positiven ganzen $b$. Die Ungleichung $|2^t-1|\ge\frac14\min(1,|t|)$ folgt auf $[-1,1]$ aus der Ableitung, außerhalb durch Monotonie. Folglich genügt $S=\lceil 8B^8/\min(1,c_0)\rceil$.

Mit $Q=\lceil\log_{4/3}(SM)\rceil$ folgt $3^Q\le3(SM)^{3{,}82}$, denn $3^{241}<4^{191}$. In der Zählschranke ergeben sich die drei Terme

$$O\left(M^2(SM)^{3{,}82}\log(2SM)+SM^2+ML/B\right).$$

- **Fester Zuschlag.** Mit $B=\lfloor L^{1/32}\rfloor$ ist die Anzahl $O_D(L^{31/32})$, gleichmäßig im Intervallanfang. Der erste Exponent liegt mit $8\cdot3{,}82/32=0{,}955$ strikt unter $31/32$.
- **Mitwachsender Zuschlag.** Nimm $D=(\log_2 L)/10$, $N=\lceil(\log_2 L)/40\rceil$ und $B=\lfloor L^{1/37}\rfloor$. Dann gilt $M\le2L^{1/40}$. Der erste Exponent ist höchstens $2/40+3{,}82(1/40+8/37)<0{,}972$ vor dem logarithmischen Faktor. Der zweite beträgt höchstens $2/40+8/37$. Der dritte ist $1+1/40-1/37<499/500$. Somit ist die Anzahl $O(L^{499/500})$.

Insbesondere gilt für eine Menge von Exponenten $k$ der natürlichen Dichte eins bei **allen** betrachteten Treffern

$$j-i>k\log_2 6+\tfrac1{10}\log_2 k.$$

Denn für $1\le k\le L$ liegt der Zuschlag für $k$ höchstens beim Zuschlag für $L$. Die eingesetzten Exponenten sind bequeme hinreichende Werte. Eine optimale Rate ist nicht bewiesen.

## Ein Beispiel mit nachprüfbaren Zahlen

Das Programm bounds.py prüft für den Zuschlag 128 und $L=10^{120}$ eine Obergrenze von **0,043 Prozent** in jedem Intervall $[u,u+L]$. Die große Länge veranschaulicht, wie grob die allgemeine Abschätzung ist. Die Rechnung verwendet keine Annahme über Bahnverläufe und keine unbekannte Konstante aus dem Irrationalitätsmaß.

Für $B=10^{13}$ wählt das Programm teilerfremde Zahlen $p=18340740190704$ und $q=11571718688839>B$ mit $2B|q\alpha-p|<1$. Es prüft die Ungleichung durch rationale Intervalle für die Logarithmen. Für $1\le b\le B$ ist $aq-bp$ eine von null verschiedene ganze Zahl. Daher gilt

$$q|a-b\alpha|\ge1-b|q\alpha-p|>1/2.$$

Somit genügen $S=8q$ und $Q=189$ bei $M=2^{32}$. Für die Intervalle verwendet das Programm $\ln n=2\sum_{j\ge0} t^{2j+1}/(2j+1)$ mit $t=(n-1)/(n+1)$. Der Rest nach 100 Termen ist höchstens $2t^{201}/(201(1-t^2))$. Die Kettenbruchsuche dient nur der Kandidatenwahl. Die abschließenden Prüfungen erfolgen direkt mit ganzen Zahlen und Brüchen.

## Prüfumfang und offene Frage

Das Archiv enthält 18 frühere und neun neue Lean-Module, die öffentlichen Beiträge, den Bericht, das Rechenbeispiel und die Protokolle. Der Lean-Kern 4.19.0 mit Std hat Thin.windowAZ und Thin.densityAZ mit höchstens den Standardaxiomen propext, Classical.choice und Quot.sound geprüft. Die asymptotischen Umformungen, das Beispiel und die Folgerung für weit rechts gelegene Intervalle sind im Bericht separat begründet.

Zur Reproduktion mit Bash, Lean 4.19.0 und Python 3 im entpackten Verzeichnis ausführen.

```bash
sha256sum -c SHA256SUMS
bash check.sh
python3 bounds.py | cmp - bounds.log
```

**Die Collatz-Vermutung bleibt offen.** Für eine vollständige Induktion müsste jeder Start größer als 1 irgendwann die Bahn eines kleineren positiven Starts treffen. Eine untere Schranke für den nötigen Zeitversatz in der Anfangsphase garantiert weder die Existenz einer Begegnung noch ihre späteste Zeit. Ein unendlicher Rest mit stark wachsenden Lücken wäre mit dem Dichtesatz vereinbar.
