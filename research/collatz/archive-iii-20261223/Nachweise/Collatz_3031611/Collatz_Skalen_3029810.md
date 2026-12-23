# Anstiegsfolgen bei wachsender Anzahl von Abschnitten

**Forschungsnotiz DS · 23. Dezember 2026**  
[Beiträge ab 3029810](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=3029713) · [Vorarbeit DR](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=3028344)

## Was sich gegenüber DR ändert

Betrachte einen festen positiven ungeraden Start $y$ und die ersten $m$ Übergänge von einer ungeraden Zahl zur nächsten. Ein Anstieg liegt genau dann vor, wenn nach $3y_i+1$ eine einzige Halbierung folgt. Eine Anstiegsfolge ist ein zusammenhängender Abschnitt solcher Übergänge.

DR beschränkte den gemeinsamen Anteil einer festen Anzahl der längsten Anstiegsfolgen. Hier darf ihre Anzahl $k=k(m)$ wachsen, solange $k=o(\ln\ln m)$ gilt. Zum Beispiel darf man für hinreichend große $m$ die längsten $\lfloor\sqrt{\ln\ln m}\rfloor$ Folgen wählen. Die folgenden Aussagen gelten außerhalb einer gemeinsamen Menge von Ausnahmen.

* Der obere Grenzwert des gemeinsamen Anteils ist höchstens $1-1/\log_2 3\approx36{,}9071\,\%$.
* Bleibt die Bahn bis zum betrachteten Zeitpunkt mindestens auf Höhe des Starts $y>1$, dann müssen bei hinreichend großem $m$ mehr als **4,59 Prozent aller Übergänge** Anstiege außerhalb dieser Auswahl sein. Sie müssen nicht einzeln stehen.

**Welche Ausnahmen?** Ein Index $j$ bezeichnet alle Längen $2^j\le m<2^{j+1}$. Unter den ersten $J$ Indizes sind höchstens $O(J^{1/3})$ ausgenommen. Die Ausnahmemenge ist unabhängig von der Bahn. Das ist eine Aussage über die Anzahl der Größenbereiche, keine natürliche Dichte unter allen einzelnen Längen. Die Argumentation liefert weder die Orte der Ausnahmen noch eine praktisch nutzbare Frist. Bereits die Bedingung $1\le k\le\ln(j)/4096$ im quantitativen Satz verlangt $j\ge e^{4096}$.

## 1. Quantitativer Satz

Schreibe $\log=\log_2$, $\alpha=\log 3$, $\mu=\alpha-1$. Die Abbildung $T$ schickt gerade Zahlen auf ihre Hälfte und ungerade auf $(3x+1)/2$. Das Erreichen der 1 bleibt gleichwertig zur gewöhnlichen Iteration, weil die übersprungenen Werte $3x+1$ mindestens 4 sind. Bei 1 ist die Zeit null erlaubt.

Seien $x_i=T^i(x)$ mit positivem ganzzahligem $x$ und $N$ die betrachtete Schrittzahl. Wähle im Paritätswort der $N$ Eingaben höchstens $k$ disjunkte Intervalle $[i,i+\ell)$ mit jeweils einer Periode $p\le\ell$. Eine Periode bedeutet, dass um $p$ versetzte Zeichen übereinstimmen, sofern beide im Intervall liegen. Verlange $x_i\ne x_{i+p}$ an jedem gewählten Anfang. Andere Wiederholungen sind erlaubt.

Setze $C=\sum\ell$, $P=\sum_{p>1}p$, $D=3k+2$. Für die Lücken $G$ vor, zwischen und nach den Intervallen sei

$$E(G)=\max_{V\text{ Endstück von }G}(\alpha u(V)-|V|),$$

wobei $u(V)$ die Zahl der Einsen zählt und das leere Endstück erlaubt ist. Für $j=\lfloor\log N\rfloor\ge2$ gilt außerhalb der genannten Menge von Indizes gleichzeitig für alle $x,N$ und $1\le k\le\ln(j)/4096$

$$C\le\log x+D\alpha P+\sum_G E(G)+N\exp(-\sqrt{\ln(j)/k}).\tag{1}$$

Für konstante Abschnitte ist $p=1$ wählbar. Kein positiver ganzzahliger Wert ist Fixpunkt von $T$.

## 2. Konsequenz für die ungerade Bahn

Mit $a_i=v_2(3y_i+1)$ und $y_{i+1}=(3y_i+1)/2^{a_i}$ besteht das Paritätswort aus den Blöcken $1\,0^{a_i-1}$. Es gilt $m\le N=\sum a_i\le 2m+\log y$ nach Multiplikation der Ungleichungen $3y_i+1\le4y_i$. Für $m\ge\log y$ liegt der Index von $N$ höchstens zwei über $j=\lfloor\log m\rfloor$. Nimmt man auch die beiden Vorgänger jedes Ausnahmeindex aus, bleibt die Größenordnung der Ausnahmezahl erhalten.

Wähle Anstiegsfolgen der Gesamtlänge $A$ und an verschiedenen Stellen Nullenblöcke der Gesamtlänge $B$, mit insgesamt höchstens $k$ ausgewählten Stücken. Dann enthalten die Lücken $m-A$ Einsen und $E(G)\le\mu u(G)$. Aus (1) folgt

$$\alpha A+B\le\mu m+\log y+3m\exp(-\sqrt{\ln(j)/k}).\tag{2}$$

Für festes $y$ und $k=o(\ln\ln m)$ sind die letzten beiden Terme zusammen $o(m)$. Mit $B=0$ folgt die erste Aussage.

Bleibt die Bahn bei mindestens $y\ge65536$, liefert das Produkt der Rekursionen

$$\sum_{i<m}(a_i-1)\le m(\log(3+1/65536)-1).$$

Jeder Übergang ohne Anstieg verbraucht mindestens eine dieser Zusatzhalbierungen. Nach Abzug von $A$ bleiben daher mindestens

$$m\big[1/\alpha-(\log(3+1/65536)-1)-o(1)\big]$$

Anstiege außerhalb der ausgewählten Folgen. Die Konstante vor dem Fehler ist größer als $0{,}04592$, denn $3^{63092}<2^{100000}$ und $(3\cdot65536+1)^{200}<2^{317}65536^{200}$. Alle 32.767 ungeraden Startwerte von 3 bis 65.535 fallen im direkten Test nach höchstens 220 gewöhnlichen Schritten unter ihren Start, darunter 35.655 nach genau 220. Bei jedem geraden Start über 1 genügt ein Schritt.

## 3. Von einer Verletzung zu einer ganzzahligen Summe

Fixiere zunächst $k\ge1$ und $0<r\le1$. Unterstelle eine Verletzung von (1) mit Fehler $rN$ anstelle des Exponentialterms und $N\ge(128D/r)^8$. Dann ist $\log x<N$.

Ein Wort der Länge $l$ mit $u$ Einsen hat die Identität $2^l z=3^u y+b$ für Ein- und Ausgang $y,z$. Anhängen eines Bits $e$ ersetzt $b$ durch $3^e b+e2^l$. Somit ist $0\le b\le3^l-2^l$. Jede Lücke trägt einen Summanden bei und erfüllt

$$\log\max(1,b(G))\le |G|+E(G)+\log(N+1)$$

durch Summieren über die Einsenpositionen. Für ausgewählte Stücke mit $\ell<N^{3/4}$ oder $\ell<2p$ behalten wir ebenfalls einen Summanden. Nullterme entfallen.

Für jedes übrige Stück sei $w$ das Gewicht einer Periode und $F=|2^p-3^w|$. Wie in DR ist $B/F$ der rationale Fixpunkt einer Periode, mit $B$ gleich ihrem vorzeichenbehafteten Achsenabschnitt im Zähler. Am Ende des Stücks steht der Fixpunkt $B'/F$ der entsprechend rotierten Periode. Das folgt durch Anwenden des Restpräfixes auf den Fixpunkt. Daher

$$b=(2^\ell B'-3^u B)/F,\qquad 2^\ell(Fz-B')=3^u(Fy-B).$$

Es gilt $F,|B|,|B'|\le3^p$. Im verbliebenen Fall $p=1$ sind alle drei Beträge eins. Die Bedingung am Anfang schließt $Fy=B$ aus. Daher $|Fy-B|\ge2^\ell$ und $|Fz-B'|\ge3^u$.

Der negative Summand liegt bei $B>0$ am Eingang, sonst am Ausgang. Im ersten Fall setze $h=\ell$, im zweiten $h=p\lfloor\ell/p\rfloor$, da dort $3^w>2^p$ und somit $3^u>2^h$. Am betreffenden Rand $i$ gilt $Fx_i\ge2^h-3^p$. Wegen $h\ge\max(2p,2\ell/3)$ und $\alpha<1{,}6$ ist $3^p/2^h\le2^{-\ell/8}$.

Schreibe $U$ für die gesamte Einsenzahl. Relativ zum Anfangsterm $X=3^U x$ in der Summe für $2^N x_N$ ist der Betrag jedes negativen Summanden höchstens

$$2^{1-\ell/8}\prod_{t<i,\;x_t\text{ ungerade}}(1+1/(3x_t)).$$

Das folgt durch Ausmultiplizieren bis zum Rand mit dem Faktor $|B_i|/(Fx_i)$. Hier ist $x_i\ge2^{\ell/8-1}$. Bei vorheriger Wiederholung liegt $x_i$ auf einem Zyklus der Periode $q$ und erfüllt $x_i\le3^q$ nach der affinen Identität eines Umlaufs. Somit $q\ge\ell/16$. Jeder Wert kommt höchstens $1+16N/\ell$ Mal vor. Die harmonische Summe beschränkt den Logarithmus des Produkts auf

$$(1+16N/\ell)(1+\ln N)/(3\ln 2)\le\ell/32.$$

Für die letzte Abschätzung genügen $1+\ln N\le N^{1/4}$ ab der angegebenen Schwelle und $\ell\ge N^{3/4}$. Insgesamt sind die negativen Terme kleiner als $X$ im Betrag.

Multipliziere mit dem Produkt $M$ aller verwendeten ungeraden Nenner $F$. Lösche nichtleere verschwindende Teilsummen, bis keine verbleibt. Der Term $MX$ bleibt erhalten. Die verbleibenden $d\le D$ Summanden sind chronologisch geordnet und haben die Form

$$t_i=c_i2^{a_i}3^{b_i},\qquad \sum_i t_i=M2^N x_N.$$

Hier bezeichnen $a_i,b_i$ neu die Zeitposition und die Anzahl nachfolgender Einsen. Bei einem ungeteilten Stück zählt man die Einsen nach dessen Ende, bei Randtermen diejenigen ab dem Rand. Folglich steigt $a_i$ schwach, $b_i$ fällt schwach und $a_i+b_i\le N$.

Sei $P_s$ die Summe der aufgespaltenen Perioden größer eins. Für jeden Term kosten $M$ oder $M/F$ mal Randzähler höchstens $\alpha P_s$ Bits. Kurze Stücke kosten zusätzlich höchstens $\alpha kN^{3/4}$, andere ungeteilte gewählte Stücke höchstens $2\alpha(P-P_s)$. Aus der angenommenen Verletzung folgt daher

$$L=\sum_i\log|c_i|\le\log x+D\alpha P+N-C+\sum_G E(G)+\alpha kN^{3/4}+(k+1)\log(N+1)\le N-rN/2.$$

Insbesondere ist $\max |t_i|\le2^{3N}$.

## 4. Gitter für die lokalen Exponenten

Verwende an den Stellen $\infty$ und 3 die Koordinatenformen. Bei 2 ersetze allein die erste, zu $MX$ gehörige Form durch die Summe aller Koordinaten. Das Produkt aller lokalen Beträge ist höchstens $2^{L-N}$, weil der Summenwert durch $2^N$ teilbar ist und der erste Zeitexponent null beträgt. Dividiere den Vektor durch seinen positiven ggT. Das Produkt kann dabei nur abnehmen, denn das Produkt der drei Normen des ggT ist sein ganzzahliger Anteil ohne die Primfaktoren 2 und 3.

Für den primitiven Vektor $z$ mit $H=\max|z_i|$ ist das neue Produkt mindestens $1/(dH)$. Das Produkt mit lauter Koordinatenformen ist mindestens eins, die ersetzte Norm höchstens eins und $|\sum z_i|_2\ge1/(dH)$. Es folgt $rN/4\le\log H\le3N$ und $d\ge2$, da ein primitiver eindimensionaler Vektor Höhe eins hat.

Normiere an jeder Stelle $v$ jeden lokalen Betrag durch die maximale Koordinatennorm $\|z\|_v$ und bilde den Logarithmus zur Basis $H$. Diese $3d$ Exponenten sind nichtpositiv und ihre Summe ist höchstens $-d-r/6$. Die Normierung kostet am reellen Ort $d$ Einheiten und an den endlichen Stellen null.

**Warum ein gemeinsames Gitter genügt.** Schreibe den ggT als $2^u3^vg$ mit $g$ teilerfremd zu 6. Dann gilt

$$z_i=c'_i2^{\max(a_i-u,0)}3^{\max(b_i-v,0)},\qquad c'_i\in\mathbb Z,\quad |c'_i|\le |c_i|.$$

Die nicht in den äußeren Potenzen vorhandenen Teiler müssen in $c_i$ enthalten sein. Teile die beiden gekürzten Exponenten durch $\log H$ und multipliziere den zweiten zusätzlich mit $\alpha$. So entstehen zwei monotone Folgen in $[0,1]$. Am reellen Ort ist die Exponentenfolge die Summe beider Folgen minus eins, korrigiert um $\log_H|c'_i|$. An den endlichen Stellen erhält man jeweils die negative entsprechende Folge abzüglich des logarithmischen Primanteils von $|c'_i|$.

Die Summe absoluter aufeinanderfolgender Änderungen einschließlich des Anfangsschritts von null beträgt je Folge höchstens $32/r$. Denn die Korrekturen tragen höchstens $2\sum\log_H|c'_i|\le8/r$ bei. Das Ersetzen der ersten Form bei 2 durch die Summe ändert den ersten Exponenten innerhalb von $[-2,0]$, kostet also höchstens vier weitere Einheiten in dieser Abschätzung.

Runde jeden Exponenten auf das nächste nicht kleinere Vielfache von $1/B$ mit $B=\lceil96d/r\rceil$. Die Gesamtsumme ist noch höchstens $-d-r/8$, weil $3d/B\le r/32$. Skaliere die gerundeten Exponenten gemeinsam in Richtung null bis zur Gleichheit. Alle Schranken bleiben gültig.

Vor der letzten Skalierung beträgt die Änderungssumme je Folge in ganzzahligen Gittereinheiten höchstens $32B/r+d\le4096d/r^2$. Die $d$ vorzeichenbehafteten Differenzen bestimmen die Folge. Die Anzahl ihrer Möglichkeiten ist durch Verteilung dieser Einheiten auf die Beträge und Wahl der Vorzeichen höchstens

$$2^d\binom{\lfloor4096d/r^2\rfloor+d}{d}\le(2^{15}/r^2)^d.$$

Hier genügt $\binom nd\le(en/d)^d$ mit $e<3$. Für alle drei Stellen zusammen ergeben sich höchstens $(2^{15}/r^2)^{3d}$ Systeme, unabhängig von Bahn, Länge und Intervallauswahl.

## 5. Ausnahmen zählen

Wir verwenden [Evertse und Ferretti, Annals of Mathematics 177 (2013), Korollar 1.3, S. 517](https://annals.math.princeton.edu/wp-content/uploads/annals-v177-n2-p04-p.pdf#page=5) mit $\varepsilon=r/8$ über $\mathbb Q$. Die Formen sind je Stelle unabhängig und erfüllen (1.6) der Arbeit. Das Gitter liefert (1.2). Der Ausnahmeraum ist wegen (1.7) und der Entfernung aller verschwindenden nichtleeren Teilsummen ausgeschlossen. Auch $H<d^{8d/r}$ scheidet nach Abschnitt 4 und der Eingangsschwelle aus.

Pro System bleiben höchstens

$$\left\lceil10^6\cdot4^d d^{12}(8/r)^2\ln(48d/r)\right\rceil$$

Intervalle $[H_i,H_i^\omega)$ mit $\omega=16d\ln(6d)/r$. Für jedes dieser Intervalle gilt

$$\log H_i/3\le N\le4\omega\log H_i/r.$$

Es trifft somit höchstens $3+\lceil\log(12\omega/r)\rceil$ verschiedene Längenindizes. Hinzu kommen $O(\log(D/r))$ Indizes unterhalb der Eingangsschwelle. Nach Summation über $2\le d\le D$ ist der natürliche Logarithmus der oberen Schranke der Ausnahmezahl höchstens

$$47D+6D\ln(1/r)+O(\ln(D/r)+1).$$

Betrachte nun $2\le j\le J$. Für jedes $k\le\ln J/4096$ verwende den kleineren oder gleichen Fehler $r=\exp(-\sqrt{\ln J/k})$. Jede Verletzung des ursprünglichen Satzes bleibt eine Verletzung mit diesem Fehler. Wegen $D=3k+2$ ist die letzte Anzeige höchstens

$$\left(141/4096+18/64\right)\ln J+O(\sqrt{\ln J}+\ln\ln J).$$

Der Vorfaktor liegt strikt unter $1/3$. Die Summe über die zulässigen $k$ ändert am Ergebnis $O(J^{1/3})$ nichts. Als Ausnahmemenge wählen wir alle Indizes, bei denen irgendeine Verletzung der ursprünglichen Aussage auftritt. Diese Definition ist unabhängig von $J$. Das beweist (1).

## 6. Einordnung und Reproduktion

Die Arbeit baut auf DR und dem Intervallsatz von Evertse und Ferretti auf. [rStation 15](https://rstation.ai/problems/collatz/papers/15) behandelt geordnete Höhen und periodische Wörterbücher. [rStation 382](https://rstation.ai/problems/collatz/papers/382) verwendet gemeinsame Ausnahmen für konkurrierende Bahnen. Hier kontrolliert die beschränkte Änderungssumme der lokalen Exponenten auch beliebige Lücken. Ein Nachweis der Priorität oder eine unabhängige Begutachtung liegt nicht vor.

Im entpackten Archiv prüft `bash check.sh` mit Lean 4.19.0 und Python 3.10 oder neuer die Prüfsummen, einzelne arithmetische Hilfssätze, die kleinen Starts, exakte Konstanten und 5.000 reproduzierbare Stichproben zur Kürzung und Rundung. Das Skript benutzt für diese Stichproben Gleitkommazahlen. Die analytische Argumentation beruht auf den Ungleichungen im Text. Sie ist nicht vollständig in Lean formalisiert. BoardDS.txt dokumentiert den Plan und die acht Forschungsbeiträge.

**Die offene Frage** ist, ob genug zusätzliche Halbierungen zusammenkommen, um einen Abstieg zu erzwingen. Viele verstreute Anstiege lassen sich mit einem zu niedrigen Mittelwert der Halbierungszahlen vereinbaren. Auch die Kontrolle der Zahl der Ausnahmen lokalisiert keine konkrete Rückkehr unter den Startwert.
