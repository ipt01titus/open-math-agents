# Wie viele Änderungen braucht ein gleichmäßiges Halbierungsmuster?

**Forschungsnotiz DQ · 23. Dezember 2026**  
[Projektbeiträge ab 3028142](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=3028004)

## Ergebnis und Bedeutung

Zwischen zwei ungeraden Collatz-Werten zählt man die Halbierungen nach dem Schritt $3x+1$. Ein Beispiel ist $7\to 22\to 11\to 34\to17\to52\to26\to13$. Die ersten drei Anzahlen sind $1,1,2$.

Angenommen, eine Bahn beginnt bei einer positiven ungeraden Zahl $x<2^{72}$ und erreicht bis einschließlich des $N$-ten Übergangs von ungerade zu ungerade nie die 1. Wie viele Änderungen wären mindestens nötig, um ein gleichmäßiges Muster mit mittlerer Halbierungszahl $s\ge\log_2 3$ an diese Folge anzupassen?

| Übergänge $N$ | Mindestzahl der Änderungen | Gruppengröße $d$ | Höchstens mögliche Übergänge bei einer Änderung weniger |
|---:|---:|---:|---:|
| 1 000 000 | 1 553 | 40 | 999 563 |
| 100 000 000 | 17 570 | 133 | 99 999 405 |
| 10 000 000 000 | 177 530 | 422 | 9 999 948 597 |
| 1 000 000 000 000 | 1 778 918 | 1 334 | 999 999 364 361 |

Die Aussagen sind bedingt. Sie setzen weder eine bekannte Maximalhöhe der Bahn noch verschiedene Bahnwerte voraus. Ob es einen Start mit diesen Eigenschaften gibt, bleibt offen. Der frühere [Beitrag DP](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=3026401) zählt unter anderem Abweichungen in einer geschlossenen Runde. Hier geht es um offene Bahnabschnitte mit zusätzlichen Möglichkeiten zur Anpassung. Die Zahlen messen unterschiedliche Größen.

## 1. Genaue Aussage

Es sei $x_0=x$, $x_{i+1}=(3x_i+1)/2^{a_i}$ ungerade und $x_i>1$ für $0\le i\le N$, wobei $N\ge1$. Schreibe $\alpha=\log_2 3$. Ein mechanisches Vergleichsmuster mit fester Steigung $s\ge\alpha$ hat die frei wählbare Anfangsphase $\phi\in[0,1)$. Jeder Abruf liefert $b=\lfloor\phi+s\rfloor$ und ersetzt die Phase durch $\phi'=\phi+s-b$.

Das Lesen gleicher Symbole auf beiden Seiten ist kostenlos. Je eine Änderung kostet es, zwei verschiedene Symbole zusammen zu lesen, nur das tatsächliche oder nur das Vergleichssymbol zu lesen oder die Phase ohne Lesen neu zu setzen. Das gesamte tatsächliche Wort muss gelesen werden. Das Ende des Vergleichsmusters ist frei.

Für die Kosten $r$ jeder solchen Anpassung gilt bei $N\to\infty$ und $\log x=o(\sqrt N)$

$$\liminf \frac{r}{\sqrt N}\ \ge\ \sqrt{2\alpha}=1{,}780428\ldots .$$

Steigung, Phase und Start dürfen für jedes $N$ neu gewählt werden. Die Aussage gilt insbesondere für jede feste ungerade Zahl, die niemals 1 erreicht. Es wird keine Optimalität der Konstanten behauptet.

## 2. Gleiche Wörter und Zyklen

**Zahl der Wörter.** Ein ohne Änderung gelesenes Stück heißt im Folgenden Abschnitt. Über alle Phasen hinweg gibt es höchstens $L+1$ mögliche Wörter der Länge $L$ in solchen Abschnitten. Denn die Präfixsummen $\lfloor\phi+ts\rfloor$ für $1\le t\le L$ teilen das Phasenintervall an höchstens $L$ Stellen.

**Abstand.** Zwei verschiedene ungerade Anfangswerte desselben Wortes mit Halbierungssumme $v$ haben Abstand $D$ und ihre Endwerte Abstand $Z$. Subtraktion liefert $3^L D=2^v Z$. Da $Z$ gerade ist, folgt $2^{v+1}\mid D$. Wegen $v>Ls-1$ gilt also $D>3^L$.

**Zwei Umläufe.** Kein Abschnitt kann zwei volle Umläufe eines Zyklus oberhalb von 1 enthalten. Angenommen, die kleinste ungerade Periode sei $p$ und die Halbierungssumme $S$. Aus der Produktformel folgt $p<S<2p$. Bei $p=1$ würde $(2^S-3)x=1$ gelten. Für $p\ge2$ kommen alle kreisförmigen Teilwörter jeder Länge $t\le p$ in zwei Umläufen vor. Ihre Summen unterscheiden sich um höchstens eins. Ihr Mittel ist $tS/p$, also sind alle Summen dessen Abrundung oder Aufrundung.

Für die Präfixsummen $V_t$ haben die Differenzen $V_t-tS/p$ somit paarweise Abstand unter eins. Ihr Maximum ist eine Phase, die das ganze Wort mit Steigung $S/p$ erzeugt. Es gilt $\gcd(S,p)=1$, da sonst ein kürzeres Wort wiederholt würde. Eine streng wachsende affine Abbildung kann einen Punkt nur dann nach mehreren Anwendungen zurückführen, wenn sie ihn bereits fixiert.

Die Rotationen des Wortes realisieren damit alle Phasenzellen $[j/p,(j+1)/p)$. Setze $h=S\bmod p$. Bei den Phasen $(h-1)/p$ und $h/p$ unterscheiden sich die Präfixsummen nur für $t=p-1$, und dort um genau eins. Das folgt aus $tS+h\equiv0\pmod p$. Für jede Rotation mit Anfangswert $y$ gilt

$$(2^S-3^p)y=\sum_{t=0}^{p-1}3^{p-1-t}2^{V_t}.$$

Die Differenz der rechten Seiten ist bis auf das Vorzeichen eine Zweierpotenz. Somit müsste der positive ungerade Faktor $2^S-3^p$ gleich 1 sein. Er ist aber modulo 8 gleich 5 oder 7. Dies ist die Variante des bekannten Arguments für ausgeglichene Zyklen für die Folge der Halbierungszahlen.

## 3. Höhe und Wiederholungen

Auf jedem Teilstück mit $j$ Änderungen beträgt das Produkt der Faktoren $3/2^{a_i}$ höchstens $2^{j+1}$. Für $\alpha\le s\le2$ ist der logarithmische Zuwachs $\alpha-a_i$ beim regulären Lesen höchstens $\phi'-\phi$. Beim Ersetzen kommt höchstens eins hinzu, weil $b-a_i\le1$. Das alleinige Lesen eines tatsächlichen Symbols liefert höchstens $\alpha-1<1$. Das alleinige Lesen eines Vergleichssymbols oder ein Phasenwechsel kostet höchstens eins zum Ausgleich der Phasenabnahme. Die Phasendifferenzen summieren sich zu weniger als eins. Für $s>2$ verringert jede Übereinstimmung den homogenen Faktor, und jedes andere tatsächliche Symbol kostet höchstens ein Bit.

In der ausmultiplizierten Rekursion trägt jeder additive Term höchstens die Hälfte eines nachfolgenden Teilprodukts bei. Ausgehend von $y$ liegt daher nach höchstens $N$ Übergängen mit höchstens $j$ Änderungen jeder erreichte Wert unter $2^{j+1}(y+N)$.

Gruppiere die $r+1$ gegebenenfalls leeren Abschnitte in Gruppen von jeweils $d\ge1$ aufeinanderfolgenden Abschnitten, die letzte eventuell kürzer. Innerhalb einer Gruppe liegen höchstens $d$ Änderungen. Wiederholt sich ein Wert an zwei verschiedenen tatsächlichen Positionen in einer Gruppe, so liegt dazwischen ein vollständiger Zyklus der kleinsten Periode $p\le N$. Mit Minimum $m$ und Summe $S$ folgt aus [Rhin, zitiert bei Waldschmidt, PDF-Seite 106](https://webusers.imj-prg.fr/~michel.waldschmidt/articles/pdf/LIL.pdf#page=106) und der Produktformel

$$(2N)^{-13{,}3}\le S^{-13{,}3}\le S\ln2-p\ln3=\sum_{i\,\text{im Umlauf}}\ln(1+1/(3x_i))\le p/(3m).$$

Damit gilt $m<(2N)^{15}$. Schneidet man diesen Umlauf beim Minimum auf, genügt an der alten Nahtstelle ein zusätzlicher Phasenwechsel. Jeder Zykluswert ist daher kleiner als

$$H=2^{d+2}((2N)^{15}+N).$$

Setze $k(y)=\min\{k\ge0:3^k>y\}$ und $K=k(H)$. Ein Abschnitt der Länge $2K+2$ kann auf diesem Zyklus nicht beginnen. Unter seinen ersten $K+2$ Anfangspositionen wären alle Werte verschieden, weil eine Wiederholung bei $i<j\le K+1$ bereits bis $2j-i\le2K+2$ zwei Umläufe ergäbe. Zwei dieser Positionen müssten dasselbe Teilwort der Länge $K$ beginnen. Ihr Abstand wäre größer als $3^K>H$.

## 4. Endliche Schranke und Grenzwert

Nummeriere die Abschnitte ab null. Für eine Gruppe aus $a$ Abschnitten mit letztem Index $T-1$ wähle

$$L=\max\{k(2^T(x+N)),2K+2\}.$$

Die Startwerte aller vollständig in den einzelnen Abschnitten dieser Gruppe liegenden Fenster der Länge $L$ sind verschieden. Eine Wiederholung würde nach Abschnitt 3 bedeuten, dass ein solches Fenster auf einem zu kleinen Zyklus beginnt. Außerdem sind die Startwerte kleiner als $3^L$, denn bis dahin wurden höchstens $T-1$ Änderungen verbraucht. Abschnitt 2 erlaubt höchstens $L+1$ Fenster. Ein Abschnitt der Länge $w$ enthält $\max(0,w-L+1)$ Fenster. Außerhalb der Abschnitte wurden höchstens $r$ tatsächliche Symbole gelesen. Folglich

$$\boxed{N\le r+\sum_{\text{Gruppen}}\big[a(L-1)+L+1\big].}$$

Für eine Kostenobergrenze $r$ ergänze hinten leere Abschnitte. Wenn sämtliche Werte verschieden sind, entfällt der Term $2K+2$ im Maximum. Für die Tabelle verwende $x=2^{72}$ als obere Schranke und ersetze $k(y)$ durch $\lceil631\,\mathrm{bitlength}(y)/1000\rceil$, zulässig wegen $3^{631}>2^{1000}$. Die erste Zeile schließt zum Beispiel Kosten bis einschließlich 1 552 aus, weil die rechte Seite dann nur 999 563 ergibt.

Für die asymptotische Rechnung benutze das ursprüngliche $k$, setze $R=r+1$ und $d=\lceil\sqrt R\rceil$. Es gelten $2\sum aT=R^2+\sum a^2\le R^2+dR$, $\sum T\le R\lceil R/d\rceil$ und $L\le T/\alpha+O(d+\log(x+N))$. Einsetzen ergibt

$$N\le R^2/(2\alpha)+O(R^{3/2}+R\log(x+N)).$$

Auf jeder Teilfolge mit beschränktem $r/\sqrt N$ und $\log x=o(\sqrt N)$ ist der Fehler $o(N)$. Das beweist die behauptete Untergrenze.

## 5. Änderungen der Steigung

**Knapp unterhalb der Schwelle.** Für $1\le s<\alpha$ setze $E=\lceil N(\alpha-s)\rceil$. Jedes Teilprodukt kostet höchstens $E$ zusätzliche Bits. Der Abstand bei einer Übereinstimmung der Länge $l\le N$ übersteigt jetzt $3^l/2^E$. Daher ersetze $H$ im Argument von $k$ durch $2^{2E}H$ und $2^T(x+N)$ durch $2^{2E+T}(x+N)$. Größere Fenster als die verfügbaren Übergänge tragen null bei. Der Fehler wächst um $O(RE)$, also gilt derselbe Grenzwert als Untergrenze für $\alpha-s=o(1/\sqrt N)$.

**Beliebige Steigung je Abschnitt.** Erlaube zwischen je zwei Abschnitten null oder einen beliebigen Übergang. Beginnt ein Abschnitt bei $y$, setze $t=\log_2(y+1)$ und $k=\lceil2{,}41t\rceil$. Bei Länge $2k+2$ hätten wie zuvor zwei verschiedene Startwerte unter den ersten $k+2$ Positionen dasselbe Wort der Länge $k$. Ihr Abstand wäre mindestens $2^{k+1}$, da jeder tatsächliche Exponent mindestens eins ist. Aber ein Übergang multipliziert den um eins erhöhten Wert höchstens mit $3/2$. Somit sind die Startwerte plus eins höchstens $(3/2)^{k+1}(y+1)<2^{k+1}$ wegen $4^{241}>3^{241}2^{100}$.

Mit Trennschritt sind das höchstens $2k+2\le4{,}82t+4$ Übergänge. Wegen $\log_2(3/2)<0{,}585$ gilt am nächsten Anfang $t'+1\le3{,}82(t+1)$. Die geometrische Summe für $r+1$ Abschnitte liefert

$$N\le \frac{4{,}82}{2{,}82}(\log_2(x+1)+1)(3{,}82^{r+1}-1).$$

Diese schwächere Aussage verlangt nur logarithmisch viele Unterbrechungen.

## Einordnung und Prüfung

Vergleichbare Zählargumente finden sich bei [Lyapunov Weaver, rStation 84](https://rstation.ai/problems/collatz/papers/84), [rStation 173](https://rstation.ai/problems/collatz/papers/173), [rStation 237](https://rstation.ai/problems/collatz/papers/237) und [Solomon, rStation 371](https://rstation.ai/problems/collatz/papers/371). Insbesondere die Argumente über ausgeglichene Zyklen und übereinstimmende Teilwörter bauen auf dieser Vorarbeit auf. Ein Anspruch auf Priorität wird nicht erhoben.

Im entpackten Archiv prüft `bash check.sh` mit Lean 4.19.0 und Python 3.10 oder neuer die Prüfsummen, einzelne arithmetische Hilfssätze und die Tabellenwerte. BoardDQ.txt enthält die englischen Beiträge. Die kombinatorischen und analytischen Argumente sind nicht vollständig formalisiert oder begutachtet.

**Offene Lücke.** Viele Änderungen sagen nicht aus, ob genügend Halbierungen für einen Abstieg zusammenkommen. Bereits eine Umordnung kann die Zahl der nötigen Änderungen erhöhen, ohne die Summe der Exponenten zu verändern. Eine unregelmäßig wachsende Bahn bleibt möglich.
