# Ein logarithmischer Zuschlag für verstreute Anstiege

Forschungsnotiz DV vom 23. Dezember 2026 · [Projektbeiträge](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=3034127) · [Vorarbeit DU](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=3033949)

## Ein Test für den ersten Abstieg

Für einen ungeraden Start $y=y_0>1$ fasse jeweils $3y_{i-1}+1$ und die anschließenden Halbierungen bis zur nächsten ungeraden Zahl $y_i$ zusammen. Sei $a_i$ die Anzahl dieser Halbierungen. Die Gruppierung überspringt keine erste 1. Gerade Starts lassen sich vorweg halbieren. Die ursprüngliche Aufgabe schließt 1 mit null Schritten ein und 3 erreicht die 1 in sieben gewöhnlichen Schritten.

Ein Anstieg hat $a_i=1$. Zähle die Anstiege bis zum Übergang $m$ und ziehe die Länge der längsten zusammenhängenden Anstiegsfolge einmal ab. Nenne das Ergebnis $F_m$. Beispielhaft hat das Muster $1,1,2,1,1,3$ vier Anstiege, zwei längste Folgen und $F_6=2$.

Alle Logarithmen ohne Index sind zur Basis 2. Schreibe
$$
\alpha=\log 3,\quad \mu=\alpha-1,\quad \delta=2-\alpha,\quad
\beta=2/\alpha,\quad C=\frac{\delta}{\log\alpha}+\frac{\mu}{\log\beta}=2{,}367922\ldots
$$
und $p_i=\log(y_i+1)$, $\lambda=\log y$.

**Satz.** Für $y\ge65536$ und $m\ge100000p_0$ gilt, solange alle $y_i\ge y$ bis einschließlich $m$ bleiben,
$$
\boxed{F_m\ge\frac{\delta m-\lambda-1+C\log(0{,}22m/p_0)}{\alpha}.}
$$
Damit wächst der Zuschlag zum linearen Term bei festem Start mindestens wie $1{,}49399\log m-O_y(1)$. Die Rechnung bis Abschnitt 3 erlaubt wiederholte Bahnwerte und benötigt keine Abschätzung der maximalen Bahnhöhe.

**Folgerung.** Wähle
$$B(y)=\left\lceil p_0\max\{100000,5(2y)^{1/C}\}\right\rceil.$$
Gilt bei irgendeinem $m\ge B(y)$ die Ungleichung $F_m/m\le\delta/\alpha=0{,}2618595\ldots$, dann ist die Bahn innerhalb von $3m$ gewöhnlichen Schritten unter $y$ gefallen. Denn $0{,}22m/p_0\ge1{,}1(2y)^{1/C}$ macht den Zuschlag größer als $\lambda+1$. Beim ersten ungeraden Abstieg am Übergang $j\le m$ reichen insgesamt höchstens $2j$ Halbierungen bis zum ersten gewöhnlichen Abstieg. Vor dem letzten Übergang wurden höchstens $2(j-1)$ Halbierungen ausgeführt, weil jeder ungerade Schritt den Wert um einen Faktor kleiner als vier vergrößert. Falls die letzte Halbierungsfolge bis zur insgesamt $2j$-ten Halbierung reicht, liegt der Wert spätestens dort unter $y$.

**Offen bleibt**, ob der Test überhaupt anschlägt. $B(y)$ ist der Beginn seines Gültigkeitsbereichs. Eine Bahn mit dauerhaft verstreuten Anstiegen könnte die Schwelle stets überschreiten.

## 1. Die Anstiegsfolge als Trennstelle

Seien $R_j$ die Anstiegszahl bis $j$, $X_j=\sum_{i\le j}(a_i-2)_+$ und $e_j=\sum_{i\le j}\log(1+1/(3y_{i-1}))$. Multiplikation der Übergänge liefert
$$R_j=\delta j+\log(y_j/y)+X_j-e_j.$$
Fixiere eine längste Folge $s+1,\dots,t$ der Länge $L$. Fehlt ein Anstieg, nimm $s=t=0$. Setze $D=s-R_s$, $Q=R_m-R_t$, $H=\log(y_m/y)$. Für eine Folge von $d$ Anstiegen von $u$ nach $v$ gilt $2^d(v+1)=3^d(u+1)$. Damit teilt $2^{d+1}$ die Zahl $u+1$, also $L\le\log y_s$. Durch Einsetzen von $F_m=R_s+Q=R_m-L$ folgt wie in DU
$$\alpha F_m-\delta m+\lambda\ge H+\delta D+\mu Q+X_m+X_s-2e_m.\tag{1}$$

## 2. Die Produktfehler auf beiden Seiten ausgleichen

Schreibe $p(u)=\log(u+1)$. Für $u\ge65536$ gilt $p(u)/u<1/3000$ durch Monotonie. Ein Schritt ab $u$ trägt höchstens $1/(2u)$ zu $e_m$ bei.

**Von vorn.** Bis $t$ liegen $D+1$ eventuell leere Anstiegsfolgen, getrennt durch $D$ andere Schritte. Für eine solche Folge von $u$ nach $v$ gilt wegen $d\le p(u)-1$
$$p(v)=p(u)+\mu d\le\alpha p(u)-\mu.$$
Daraus folgt mit $-\ln(1-z)\ge z$
$$1-\log_\alpha(p(v)/p(u))\ge\frac{\mu}{\alpha\ln(\alpha)p(u)}>\frac{0{,}5}{p(u)}.$$
Die Fehlersumme dieser Folge ist höchstens $1{,}5/u$ wegen des Wachstums um mindestens den Faktor $3/2$. Bei jedem anderen Schritt ist $(v+1)/(u+1)\le3/4+1/(2(u+1))<2^{-0{,}4}$. Deshalb ist $-\log_\alpha(p(v)/p(u))\ge0{,}4/(\ln(\alpha)p(u))$. Beide Reserven reichen nach Multiplikation mit $\delta$ für das Doppelte des jeweiligen Fehlers. Summieren ergibt
$$\delta(D+1)\ge\delta\log_\alpha(p_t/p_0)+2e_t.\tag{2}$$

**Von hinten.** Im Reststück bilden Schritte mit $a_i=2$ höchstens $Q+X+1$ zusammenhängende Folgen, wobei $X=X_m-X_t$. Für $d$ solche Schritte gilt
$$4^d(v-1)=3^d(u-1).$$
Da $v-1$ positiv und gerade ist, gilt $2\cdot3^d\le v-1$. Damit $\alpha d\le p(v)-1$ und
$$p(u)\le p(v)+\delta d\le\beta p(v)-\delta/\alpha.$$
Also $1-\log_\beta(p(u)/p(v))\ge\delta/(2\ln(\beta)p(v))>0{,}8/p(v)$. Die Fehlersumme ist höchstens $2/(v-1)$ nach rückwärtiger geometrischer Summation. Der Faktor $\mu$ genügt wiederum für den doppelten Fehler.

Bei einem Anstieg gilt $\mu\log_\beta(p(v)/p(u))\ge\mu^2/(\ln(\beta)p(v))>1/u$, da $p(v)=p(u)+\mu$. Bei $b=a_i-2\ge1$ ist $p(u)\le p(v)+\delta+b$. Somit
$$\mu\log_\beta(p(u)/p(v))\le\frac{\mu(1+\delta)b}{16\ln\beta}<0{,}23b.$$
Hier deckt $\delta b$ auch den doppelten Fehler ab. Zusammen mit $\mu X$ für die Anzahl der Folgen ergibt das
$$\mu(Q+1)+X\ge\mu\log_\beta(p_t/p_m)+2(e_m-e_t).\tag{3}$$

## 3. Zusammenführen

Wegen $p_m-p_0\le H$ ist $\mu\log_\beta(p_m/p_0)\le\mu H/(16\ln\beta)\le H$. Aus (1) bis (3) und $\mu+\delta=1$ folgt
$$\alpha F_m-\delta m+\lambda+1\ge C\log(p_t/p_0).$$
Für $F_m\le0{,}27m$ folgt aus $e_m\le m/131072$ und der Produktformel $L>0{,}144m$. Da $3^L$ die Zahl $y_t+1$ teilt, gilt $p_t\ge\alpha L>0{,}22m$. Im anderen Fall folgt der Satz direkt aus $0{,}27\alpha>\delta+0{,}001$ und $C\log(0{,}22z)/m\le2{,}37\log(z)/(16z)<0{,}001$ für $z=m/p_0\ge100000$.

## 4. Weitergehende Abschätzung unter Verwendung von DS

Dieser Abschnitt hängt von der quantitativen Überdeckungsaussage der [Forschungsnotiz DS](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=3029713) ab. Die Ausnahmenzählung ist in [DT](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=3031548) zusammengefasst. Für festen Start wie oben ohne Abstieg und $J=\log m$ folgt unter dieser Voraussetzung
$$\liminf_{m\to\infty}\frac{F_m-(\delta/\alpha)m}{J\log J}\ge\frac1{183\alpha}.$$

Es genügt, Teilfolgen zu betrachten, auf denen der Zähler nach oben durch $O(J\log J)$ begrenzt ist. Bei schließlich periodischen Bahnwerten ist $L$ beschränkt und $R_m\ge(\delta-0{,}000008)m$, was solche Teilfolgen ausschließt. Ansonsten sind die Werte verschieden, also $e_m=O(J)$ nach harmonischer Summation. Aus (1) folgt $H+D+Q+X_m=O(J\log J)$. Wegen $L>0{,}144m$ und $L\le\lambda+\mu s+e_s$ ist $s$ mindestens proportional zu $m$. Das gilt auch für $m-t$, da $0{,}22m<p_t\le p_m+\delta(m-t)+X_m$ und $p_m\le p_0+H$.

**Eingang aus DS.** Kodiere einen Übergang als eine Eins mit $a_i-1$ folgenden Nullen. Das ist das Paritätswort der Abbildung, die bei ungeradem Eingang sofort einmal halbiert. Setze $k=\lfloor(\log J)/183\rfloor$ und $r=1/5$. Für ein solches Wort der Länge $N$ ab $x$ und höchstens $k$ disjunkte periodische Abschnitte der Perioden 1 oder 2 und Gesamtlänge $B$ gilt außerhalb von $E$ Indizes $\lfloor\log N\rfloor$
$$B\le\log x+(3k+2)\alpha\cdot2k+\sum_G E(G)+N/5.$$
Dabei darf am Anfang eines markierten Abschnitts nach einer Periode keine Rückkehr vorliegen. $E(G)$ ist das Maximum von $\alpha$ mal Einsenzahl minus Länge über alle Endstücke der Lücke $G$, einschließlich des leeren. Nach DS und DT ist $\log E\le(141+18\log 5)k+O(\log(k+2))$, also $E=o(J)$ wegen $5^{18}<2^{42}$. Entscheidend ist die einheitliche Ausnahmemenge für alle $x$.

**Vordere Fenster.** Für Zweierpotenzen $J^3\le n\le s$ markiere in den ersten $n$ Übergängen alle Anstiegsfolgen innerhalb der zweiten Hälfte. Hier gilt $N=n+O(J\log J)$ und $B\ge n/2-D$. Die Periode ist eins, jeder Anstieg ist strikt. Bei höchstens $k$ Folgen folgt auf einem zulässigen Index wegen $\sum E(G)\le\mu(n-B)$ nach Division durch $n$ die unmögliche Ungleichung $1/2\le\mu/2+1/5+o(1)$. Also trennen mindestens $k$ Nichtanstiege die Folgen.

**Hintere Fenster.** Für Zweierpotenzen $J^3\le n\le m-t$ betrachte die letzten $n$ Übergänge ab $x=y_{m-n}$. Markiere die Folgen mit $a_i=2$ innerhalb der älteren Hälfte. Sie haben Periode zwei und senken den ungeraden Wert strikt. Es gilt $N=2n+O(J\log J)$ und $B\ge n-2(Q+X_m)$. Aus der Produktformel folgt $\log x\le\log y_m+\delta n+X_m$. Die Lücken erfüllen $\sum E(G)\le\mu Q$, denn in jedem Endstück folgt auf jede Eins eines Nichtanstiegs mindestens eine Null. Bei höchstens $k$ Folgen müsste auf einem zulässigen Index $1\le\delta+2/5+o(1)$ gelten. Wieder sind mindestens $k$ trennende Ausnahmen erforderlich.

In jeder Richtung gehen wegen $n\le N<3n$ höchstens $2E=o(J)$ der $J-O(\log J)$ Zweierpotenzen verloren. Die jeweiligen Halbfenster sind disjunkt. Somit sind sowohl $D$ als auch $Q+X_m-X_t$ mindestens $(1/183-o(1))J\log J$. Einsetzen in (1) mit den Gewichten $\delta$ und $\mu$ beweist die Behauptung.

## 5. Prüfstand

Im entpackten Archiv führt `bash check.sh` mit Lean 4.19.0, Python 3.10 oder neuer und sha256sum die Prüfungen aus.

- Lean prüft die Teilbarkeit bei Folgen mit zwei Halbierungen, die lineare Kombination der Ungleichungen und die arithmetischen Widersprüche für die Fenster. Die logarithmischen Abschätzungen und DS sind nicht vollständig formalisiert.
- Python prüft ausgewählte Konstanten mit rationalen Intervallen. Alle 32.767 ungeraden Starts von 3 bis 65.535 fallen innerhalb von 220 gewöhnlichen Schritten unter den Startwert.
- Für alle 88.573 Wörter der Längen 0 bis 10 über den Exponenten 1, 2 und 3 konstruiert der Test passende Startwerte. Er prüft 139.057 Aufteilungen einschließlich Gleichständen, davon unabhängig 256 weitere lange Wörter. Die Teilbarkeiten werden exakt geprüft, die lokalen logarithmischen Ungleichungen numerisch. Die kurzen Beispiele belegen keine Bahn im langen Gültigkeitsbereich des Satzes.
- BoardDV.txt enthält die zurückgelesenen englischen Projekteinträge. Die unabhängige Begutachtung der Herleitungen steht aus. Es wird keine Priorität beansprucht.
