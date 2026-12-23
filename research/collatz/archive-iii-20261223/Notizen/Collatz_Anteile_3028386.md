# Wie viel Platz bleibt für lange Anstiege in einer Collatz-Bahn?

**Forschungsnotiz DR · 23. Dezember 2026**  
[Beiträge ab 3028386 bei Left to Solve](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=3028344)

## Das Ergebnis für ungerade Zahlen

Für einen beliebigen festen positiven ungeraden Start $y_0$ schreiben wir

$$a_i=v_2(3y_i+1),\qquad y_{i+1}=(3y_i+1)/2^{a_i}.$$

Bei $a_i=1$ steigt der ungerade Wert. Wir betrachten die ersten $m$ Übergänge und setzen $\alpha=\log_2 3$, $\mu=\alpha-1$.

* Wähle eine feste Anzahl disjunkter Abschnitte mit durchgehend $a_i=1$. Ihre Gesamtlänge sei $A$. Man darf jeweils die längsten wählen.
* Addiere unabhängig davon eine feste Anzahl der größten Werte $a_i-1$ zu $B$. Jeder Index zählt höchstens einmal. Auch die leere Auswahl ist erlaubt.

**Behauptung.** Für $m\to\infty$ gilt auch bei wiederholten Bahnwerten

$$\boxed{\alpha A+B\le \mu m+o(m).}$$

Insbesondere ist der obere Grenzwert von $A/m$ höchstens $1-1/\log_2 3=0{,}369070246\ldots$. Das gilt zum Beispiel für die zehn längsten Anstiegsfolgen zusammen. Die Zahl zehn könnte durch jede andere vorab festgelegte Zahl ersetzt werden. Die Auswahl der Positionen darf sich mit $m$ ändern. Falls $B/m$ auf einer Teilfolge gegen $\mu$ geht, muss dort sogar die längste Anstiegsfolge relativ zu $m$ verschwinden.

**Was die Zahl nicht sagt.** Die Gesamtheit aller verstreuten Anstiege kann einen höheren Anteil haben. Die Rechnung liefert keine konkrete Mindestlänge, ab der ein endlicher Anteil unter 36,91 Prozent liegt. Wie bisher bleibt die Möglichkeit offen, dass eine sehr unregelmäßige Bahn niemals unter ihren Startwert fällt.

## 1. Allgemeine Aussage über periodische Abschnitte

Die verkürzte Abbildung $T$ schickt gerade $x$ auf $x/2$ und ungerade $x$ auf $(3x+1)/2$. Das Überspringen des geraden Zwischenwerts $3x+1\ge4$ ändert nichts daran, ob 1 erreicht wird. Die ursprüngliche Aufgabe für alle positiven Zahlen schließt $x=1$ mit null Schritten ein.

Seien $x_i=T^i(x)$ und $w_i=x_i\bmod 2$ für $0\le i<N$. Alle folgenden Logarithmen außer $\ln$ sind zur Basis 2. Die positive ganze Startzahl darf variieren mit $\log x=O(N)$. Wähle höchstens $k$ disjunkte Intervalle $[i,i+\ell)$ mit jeweils einer Periode $p\le\ell$ ihres Paritätswortes. Das heißt $w_j=w_{j+p}$, sofern beide Positionen im Intervall liegen. Es genügt eine beliebige Periode, die Länge muss kein Vielfaches davon sein. Vorausgesetzt wird an jedem gewählten Anfang

$$x_i\ne x_{i+p}.$$

Sonstige Wiederholungen sind zulässig. Schreibe $C=\sum\ell$, $P=\sum p$. Die Lücken $G$ vor, zwischen und nach den Intervallen dürfen beliebige Wörter enthalten. Mit $u(V)$ als Anzahl der Einsen im Wort $V$ sei

$$E(G)=\max_{V\text{ Endstück von }G}(\alpha u(V)-|V|),$$

wobei auch das leere Endstück zählt. Für festes $k$ gilt

$$C\le \log x+(3k+2)\alpha P+\sum_G E(G)+o(N).\tag{1}$$

Ist $\log x+P=o(N)$, folgt wegen $E(G)\le\mu u(G)$ die Kette

$$C\le\mu\sum_G u(G)+o(N)\le\mu(N-C)+o(N).$$

Beispielsweise scheiden auf einer festen aperiodischen Bahn zwei gleichzeitig auftretende Abschnitte von 44 bis 69 und von 84 bis 100 Prozent des Präfixes mit jeweils sublinearer Periode für unendlich viele durch 100 teilbare $N$ aus. Zusammen belegen sie 41 Prozent. Die einfachere Einzelprüfung $\ell\le\mu i+o(N)$ lässt beide Längen für sich genommen zu.

**Folgerung für die ungerade Bahn.** Für $m$ ungerade Übergänge besteht das verkürzte Wort aus den Teilwörtern $1\,0^{a_i-1}$. Seine Länge erfüllt $N=\sum a_i\le 2m+\log y_0$, weil $3y+1\le4y$ und $y_m\ge1$. Markiere die zu $A$ gehörenden Einsenblöcke und die zu $B$ gehörenden nichtleeren Nullenblöcke. Ihre Perioden sind eins. Kein positiver ganzzahliger Wert ist Fixpunkt von $T$. Daher greift (1) selbst auf einer zyklischen Bahn. In den Lücken liegen $m-A$ Einsen. Aus $A+B\le\mu(m-A)+o(m)$ folgt die Behauptung.

## 2. Zerlegung der affinen Rekursion

Für ein Wort $V$ der Länge $l$ mit $u$ Einsen gilt

$$2^l x_{\rm aus}=3^u x_{\rm ein}+b(V).$$

Der leere Anfang hat $b=0$. Anhängen eines Bits $e$ ersetzt $b$ durch $3^e b+e2^l$. Daraus folgt induktiv $0\le b(V)\le3^l-2^l$. Jede Eins an Position $j$ einer Lücke trägt $2^j$ mal drei hoch der Anzahl nachfolgender Einsen bei. Somit

$$\log\max(1,b(G))\le |G|+E(G)+\log(N+1).\tag{2}$$

Für einen Widerspruch zu (1) genügt eine Folge mit einem Fehler von mindestens $\varepsilon N$ für ein festes $\varepsilon>0$. Durch Übergang zu einer Teilfolge können wir die Anzahl der Intervalle fixieren und alle $\ell/N$ konvergieren lassen. Stücke mit $\ell=o(N)$ lassen wir als einzelne Summanden stehen, deren gesamte logarithmische Größe $o(N)$ beträgt. Bei $\ell<2p$ genügt die Schranke $2\alpha p$ für die logarithmische Größe. Reine Nullenstücke tragen nichts bei.

Für die übrigen ausgewählten Stücke gilt $\ell\ge cN$ für ein festes $c>0$ und $\ell\ge2p$. Sei $w$ die Zahl der Einsen in der ersten Periode $W$. Deren affine Abbildung hat den rationalen Fixpunkt

$$B/D,\qquad D=|2^p-3^w|,\quad B=\operatorname{sgn}(2^p-3^w)b(W).$$

Sein Bild am Ende des Stücks ist $B'/D$, der Fixpunkt der um $\ell\bmod p$ rotierten Periode. Tatsächlich bildet die Anwendung des Restpräfixes den Fixpunkt auf einen Fixpunkt der rotierten Abbildung ab, wie man durch Vertauschen der beiden Teilwörter der Periode sieht. Beide Abbildungen besitzen jeweils nur einen Fixpunkt. Es gilt $|B|,|B'|,D\le3^p$. Mit $u$ Einsen im ganzen Stück und Ein- und Ausgangswert $y,z$ folgt

$$b(\text{Stück})=(2^\ell B'-3^u B)/D,\qquad 2^\ell(Dz-B')=3^u(Dy-B).$$

Da $y$ kein Fixpunkt der Periode ist, sind beide Klammern ungleich null. Teilerfremdheit liefert $|Dy-B|\ge2^\ell$ und $|Dz-B'|\ge3^u$.

## 3. Warum der Anfangsterm erhalten bleibt

Bezeichne die gesamte Einsenzahl mit $U$. In der Gleichung für $Z=2^N x_N$ ist der Anfangsterm $X=3^U x$. Jeder weitere Summand wird mit zwei hoch seiner Startposition und drei hoch der Anzahl nachfolgender Einsen multipliziert. Wir spalten nur die ausgewählten Stücke aus Abschnitt 2 mit rationalen Fixpunkten auf.

Ist $B>0$, hat der negative Term seinen Ursprung am Eingang. Setze $h=\ell$. Ist $B<0$, liegt er am Ausgang. Setze dann $h=p\lfloor\ell/p\rfloor$. Für diesen Fall gilt $3^w>2^p$, also $3^u>2^h$. In beiden Fällen ist $h\ge\max(2p,2\ell/3)$. Am betreffenden Rand $j$ mit Zähler $B_j$ gilt folglich

$$D x_j\ge 2^h-3^p.$$

Wegen $\alpha<2$ sind $x_j$ exponentiell groß und $|B_j|/(Dx_j)$ exponentiell klein in $N$. Das Verhältnis des negativen Summanden im Betrag zu $X$ ist genau

$$\frac{|B_j|}{Dx_j}\prod_{i<j,\;x_i\text{ ungerade}}\left(1+\frac{1}{3x_i}\right).$$

Das Produkt wächst höchstens polynomial. Bei verschiedenen positiven Werten folgt dies aus der harmonischen Summe. Gab es bereits eine Wiederholung, liegt $x_j$ auf einem Zyklus der kleinsten Periode $q$. Aus der affinen Gleichung eines Umlaufs mit $v$ Einsen ergibt sich $x_j=b/(2^q-3^v)\le3^q$, weil der Nenner eine positive ganze Zahl ist. Also ist $q$ mindestens proportional zu $N$. Jeder Wert kommt im Präfix höchstens beschränkt oft vor. Wieder genügt die harmonische Summe.

Die höchstens $k$ negativen Summanden haben zusammen schließlich einen kleineren Betrag als $X$. Setze $M$ gleich dem Produkt aller verwendeten ungeraden Nenner $D$. Nach Multiplikation mit $M$ entferne wiederholt nichtleere Teilsummen vom Wert null. Der Term $MX$ kann nie entfernt werden. Es bleiben höchstens $3k+2$ ganze Summanden $t$ mit Summe $MZ$ und ohne verschwindende nichtleere Teilsumme.

## 4. Zahlentheoretische Abschätzung

Für ganze $t\ne0$ schreibe $f(t)=|t|/(2^{v_2(t)}3^{v_3(t)})$. Setze $f(0)=1$ für weggelassene Terme. Verwende [Evertse, On sums of S-units and linear recurrences, Satz 2, Gleichung (14), S. 228](https://www.numdam.org/item/CM_1984__53_2_225_0.pdf#page=5) über den rationalen Zahlen mit Stellenmenge $S=\{\infty,2,3\}$ und Teilmenge $\{2\}$. Die in Abschnitt 3 erhaltenen Summanden erfüllen die dort verlangte Bedingung für sämtliche nichtleeren Teilsummen. Das Produkt ihrer lokalen Beträge über die drei Stellen ist jeweils $f(t)$. Die größte 2-adische Norm beträgt mindestens $2^{-v_2(x)}$, denn $MX$ ist noch vorhanden. Da $M$ ungerade ist, ergibt sich für jedes feste $\delta>0$

$$\left(\prod_t f(t)\right)2^{-N-v_2(x_N)}
\ge c_{\delta,k}\,2^{-v_2(x)}\big(\max_t|t|\big)^{-\delta}.$$

Die Konstante kann als Minimum über die endlich vielen Dimensionen gewählt werden. Alle Terme haben höchstens $O(N)$ Bits, da $\log x=O(N)$ und alle Intervalllängen zusammen höchstens $N$ betragen. Nach Logarithmieren dürfen wir den Verlust $O(\delta N)-\log c_{\delta,k}$ in einer einseitigen Abschätzung als $o(N)$ behandeln, indem wir zuerst $N\to\infty$ und danach $\delta\downarrow0$ nehmen.

Sei $P_s$ die Periodensumme der aufgespaltenen Stücke. Pro Term kostet die Nennerbeseitigung einschließlich eines eventuellen Randzählers höchstens $\alpha P_s$ Bits, denn $M\le3^{P_s}$ und $(M/D)|B_j|\le3^{P_s}$. Faktoren aus Zweier- und Dreierpotenzen fallen bei $f$ weg. Der Anfangsterm kostet zusätzlich $\log f(x)$. Die nicht aufgespaltenen ausgewählten Stücke kosten zusätzlich höchstens $2\alpha(P-P_s)+o(N)$. Nicht aufgespaltene Lücken kosten zusätzlich jeweils $\log f(b(G))$. Auch entfernte Summanden darf man in dieser oberen Schranke mitzählen, da die Beiträge nichtnegativ sind. Daher

$$N+v_2(x_N)\le\log x-\alpha v_3(x)+(3k+2)\alpha P+\sum_G\log f(b(G))+o(N).$$

Mit (2) und $\sum_G |G|=N-C$ folgt (1). Damit ist auch die in Abschnitt 2 angenommene Folge mit positivem linearem Fehler ausgeschlossen.

## 5. Prüfungen, Vorarbeiten und Grenze des Ansatzes

Das Archiv enthält die englischen Projektbeiträge und ein Prüfskript. Nach Entpacken führt `bash check.sh` mit Lean 4.19.0 und Python 3.10 oder neuer die Prüfungen aus.

* **Lean** prüft unter anderem die Teilbarkeit an beiden Rändern, die Induktionsarithmetik für $b$ und vereinfachte numerische Ungleichungen. Der analytische Gesamtbeweis ist nicht formalisiert.
* **Python** prüft die Identitäten für 24.462 Fälle ohne exakte Schleife bei Perioden von 1 bis 9 und Längen von $2p$ bis $5p-1$. Zusätzlich prüft es 119.410 gemischte Zerlegungen bei Startwerten bis 32.768. Diese Fälle sind Tests der Algebra. Die asymptotische Schranke folgt aus der Herleitung, sie wird durch diese Tests nicht zertifiziert.

[Arbeit 15](https://rstation.ai/problems/collatz/papers/15) behandelt periodische Wörterbücher und die Erhaltung des Anfangsterms bei Kürzungen. [Arbeit 173](https://rstation.ai/problems/collatz/papers/173) untersucht die Komplexität von Teilwörtern. [Arbeit 276](https://rstation.ai/problems/collatz/papers/276) untersucht synchronisierte Unterschiede zweier Wörter. Der hier verwendete Ansatz lässt in einer einzelnen Bahn beliebige Lücken zu und berechnet für jede Lücke nur einen affinen Summanden. Eine unabhängige Begutachtung und ein Nachweis der Priorität liegen nicht vor.

**Offen bleibt die Richtung der Gesamtbewegung.** Zum Beispiel hat das abstrakte wiederholte Halbierungsmuster $1,2,1,2,\ldots$ nur kurze Anstiegsfolgen und kleine Einzelüberschüsse. Die Ungleichung für $A,B$ allein lässt dieses Muster zu, obwohl die mittlere Halbierungszahl $1{,}5$ unter $\alpha$ liegt. Das Beispiel illustriert ausschließlich die Grenze dieser einen Ungleichung. Eine tatsächliche endlose Realisierung durch einen positiven Start ist damit nicht behauptet.
