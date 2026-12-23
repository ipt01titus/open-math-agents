# Collatz – Der erste Schritt nach dem Anstieg

19. Dezember 2026 · [Projektbeitrag 2879626 und Beweisteile](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=2879117) · [Vorarbeit 2876921](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=2876262)

**Für jeden Start $x=4^r-1$ mit $r\ge1$ gibt es jetzt eine explizite Rückführung auf einen kleineren Start.** Das frühere Zeitfenster endete bei Schritt $4r$. Ein einziger weiterer Schritt genügt für die gesamte Familie. Für die allgemeine Collatz-Vermutung bleibt eine unendliche Restmenge zu behandeln.

## Ziel und Bedeutung der Frist

Der [Originalsatz in Lean](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Wikipedia/CollatzConjecture.lean#L53) verlangt einen Besuch bei 1 für jeden positiven Start. Der gewöhnliche Schritt $C$ halbiert eine gerade Zahl und ersetzt eine ungerade Zahl $x$ durch $3x+1$. Die [verkürzte Variante](https://www.erdosproblems.com/1135) halbiert bei ungeradem Start sofort mit. Der ausgelassene Zwischenwert ist immer größer als 1. Beim Startwert 1 genügt Schritt 0 und beide Varianten kehren auch später zu 1 zurück.

Alle Zeiten in diesem Bericht zählen gewöhnliche Schritte. Wir suchen für $x>1$ eine Begegnung

$$
C^i(x)=C^j(y),\qquad 0<y<x,\quad i\le L,\quad j\le i+D.
$$

$L$ begrenzt die Zeit auf der größeren Bahn. $D$ ist die höchstens erlaubte Mehrzeit auf der kleineren. Wenn jede Zahl über 1 irgendeine solche Begegnung mit endlichen Zeiten hat, folgt die Vermutung durch starke Induktion. Auch nach einem früheren Besuch bei 1 trifft die kleinere Bahn über den Zyklus wieder die 1.

## 1. Die ganze Familie $4^r-1$

Für $x=4^r-1$ setze $y=\lfloor x/2\rfloor=2^{2r-1}-1$. Der Satz **mersenneFoldT** liefert

$$
C^{4r+1}(x)=C^{4r}(y)=\frac{9^r-1}{2}.
$$

Zum Beispiel trifft 15 nach neun Schritten auf 40. Der kleinere Start 7 braucht dafür acht Schritte. Bei 3 und 1 liegt der Treffpunkt 4 im Zyklus. Daher folgt im kleinsten Fall keine Differenz von eins für die ersten Besuchszeiten bei 1. Für $r\ge2$ folgt aus **timeT**, dass die erste Besuchszeit für $x$ genau um eins größer ist als die für $y$, sofern letztere existiert.

**Beweis.** Der [bekannte Anstieg](https://planetmath.org/theoremoncollatzsequencesstartingwithmersennenumbers) führt von $2^m-1$ nach $2m$ Schritten zu $3^m-1$. Damit erreicht $x$ nach $4r$ Schritten $9^r-1$. Eine weitere Halbierung ergibt den Treffpunkt. Von $y$ aus erreicht man nach $4r-2$ Schritten $3^{2r-1}-1$. Wegen $3^{2r-1}\equiv3\bmod4$ ist die Hälfte ungerade. Der folgende Schritt ergibt

$$
3\frac{3^{2r-1}-1}{2}+1=\frac{9^r-1}{2}.
$$

**Wann ist das der früheste Treffer mit irgendeinem kleineren Start?** Für $0\le D\le16$ beantwortet **sharpT** diese Frage exakt. Bei $D\ge15$ und $r\equiv10\bmod243$ ist die früheste Zeit $i=1$. Sonst ist sie $i=4r+1$. Insbesondere ist die Frist bei $D=0$ immer scharf. Bei größeren Budgets machen wir keine Aussage über die früheste Zeit. Die sieben früher bewiesenen Familien mit frühen Kontakten behalten ihren Wert, weil sie kürzere Wege liefern.

## 2. Ein exakter Test für allgemeine ungerade Starts

Schreibe $x+1=2^m w$ mit ungeradem $w$ und setze $A=3^m w$. Der erste Anstieg endet bei $C^{2m}(x)=A-1$. Für $A\equiv1\bmod4$ gilt dieselbe Rückführung auf $\lfloor x/2\rfloor$ bei $i=2m+1$ und $j=2m$ (**foldT**).

Für **alle ungeraden $x\ge243$** beweist **allT**, dass bei $L=2m+3$ und $D=16$ ein Treffer genau dann existiert, wenn mindestens eine der folgenden Bedingungen gilt.

- $m=1$. Dann fällt die Bahn spätestens in Schritt 3 unter $x$.
- $A\equiv1\bmod4$.
- $x$ erfüllt mindestens eine Zeile der Restklassentabelle $G$.

| Modulus | Erlaubte Reste für $G$ |
|---:|---|
| 3 | 2 |
| 9 | 4 |
| 81 | 10, 60 |
| 729 | 45, 159, 273, 330, 433, 592, 604 |

**Warum die Liste vollständig ist.** Während des Anstiegs lässt sich ein zulässiger Treffer auf einen Weg zum Wert $3x+1$ zurückverfolgen. Für $m\ge2$ und $A\equiv3\bmod4$ ist die erste Hälfte $(A-1)/2$ ungerade. Der folgende Schritt erreicht $(3A-1)/2$. Neben dem bekannten Vorgänger ist ein Eintritt über $3A-1$ möglich. Dieser Wert ist exakt $C^{2m}(3x+2)$. Die Rückwärtsrechnung aus Beitrag 2876921 führt damit auf den zweiten Zielwert $3x+2$. Der nächste Schritt erreicht einen Wert $2\bmod3$, der nur durch Halbierung betreten werden kann und noch über dem Start liegt.

Bei beiden Zielwerten bleiben höchstens 17 Rückwärtsschritte. Die Beweise **treeDoneT**, **treeStartT** und **treeSoundT** prüfen alle möglichen Vorgänger symbolisch. Jeder Knoten beschreibt eine lineare Gleichung $ax+b=cv+e$. Für einen geraden Vorgänger wird $v$ verdoppelt. Für einen ungeraden Vorgänger muss $v=3u+1$ gelten. Die Rechnung verfolgt jeden möglichen Zweig, bis ein kleinerer Wert möglich wird oder die Frist abläuft. Die arithmetischen Bedingungen an den Endpunkten liefern $G$. **gatePathsT** und **reachExtraT** konstruieren die Gegenrichtung.

## 3. Ein zusätzlicher Schritt und eine Gegenfamilie

Für $m\ge2$ und $A\equiv3\bmod8$ gilt $C^{2m+4}(x)=(3A-1)/8$. Unter diesen Voraussetzungen charakterisiert **fourthU** die Treffer bis $2m+4$ bei $D=16$. Es genügt und ist notwendig, dass $G(x)$ gilt, $m=2$ ist oder zugleich $m\le5$ und $A\equiv11\bmod16$ gelten. Im letzten Fall ist der alternative ungerade Vorgänger $(A-3)/8$ durch 3 teilbar. Er hat rückwärts nur Verdopplungen als Vorgänger. Er muss daher selbst kleiner als $x$ sein, falls dieser Zweig hilft.

Die Grenze ist echt. Für jedes $n\ge0$ und $m=36n+21$ scheitert der Test bei $x=2^m-1$. Hier gelten $x\equiv7\bmod27$ und $A\equiv3\bmod8$. **delayedU** beweist, dass keine Begegnung bis $2m+4$ mit höchstens 16 zusätzlichen Schritten möglich ist. Auch der Startwert 327 scheitert bis Schritt 10, fällt aber in Schritt 34 auf 250. **missedU** bestätigt das Ausbleiben des frühen Treffers und den späteren Abstieg in Lean.

## 4. Wie viel bleibt zu prüfen?

**Dichte des isolierten Tests.** Die Tabelle erfasst $243+81+18+7=349$ verschiedene Reste modulo 729. Für festes $m$ und festes ungerades $w\bmod16$ sind die Werte von $x$ modulo 729 gleichverteilt, weil die Schrittweite $2^m\cdot16$ zu 729 teilerfremd ist. Unter ungeraden Starts besitzt $m=k$ die natürliche Dichte $2^{-k}$ für $k\ge1$. Die Summe der Dichten ab $k>K$ ist $2^{-K}$, also verschwindet der Rest beim Grenzübergang. Nach dem Test bis $2m+3$ bleiben unter den ungeraden Starts

$$
\frac12\cdot\frac12\cdot\frac{380}{729}=\frac{95}{729}.
$$

Der Zusatztest entfernt davon $23/64$. Bei $m=2$ sind es die Hälfte der Fälle dieser Gruppe, bei $m=3,4,5$ jeweils ein Viertel. Die bedingten Gewichte dieser vier Gruppen sind $1/2,1/4,1/8,1/16$. Einschließlich der sofort absteigenden geraden Zahlen erreichen somit rund **95,83 %** aller positiven Starts unter den genannten Regeln einen kleineren Start oder dessen Bahn. Das ist eine elementare Dichteberechnung aus den bewiesenen Kriterien. Sie sagt nichts über den Anteil eines fertigen Beweises aus.

**Kombination mit dem früheren Filter.** Die folgende Rechnung betrifft eine bereits vorher stark ausgewählte Menge. **residualU** beweist die Äquivalenz der allgemeinen Vermutung mit der verbleibenden Trefferaussage für die gefilterten Kandidaten. Der Test umfasst die positiven Starts unter 1 019 215 872, die Grundstufe bis 242 ist separat behandelt.

| Berechnung | Anzahl |
|---|---:|
| Kandidaten des früheren Bandfilters | 24 915 465 |
| Nach Entfernen gerader Werte und der Klasse 273 modulo 729 | 24 853 907 |
| Zusätzlich erledigt durch $m=1$ | 100 |
| Zusätzlich erledigt durch Halbierung des Starts | 5 635 240 |
| Zusätzlich erledigt durch die übrigen Restklassen | 1 141 812 |
| Zusätzlich erledigt durch den vierten Schritt | 1 538 328 |
| Verbleibende Kandidaten | **16 538 427** |

Die Prüfliste schrumpft um 8 315 480 Einträge oder **33,46 %**. Die verbleibenden Einträge sind offene Fälle dieses Filters. Es handelt sich nicht um festgestellte Gegenbeispiele.

## Prüfung und Reproduktion

Die zehn öffentlich hinterlegten Beweisteile wurden zurückgelesen, mit der lokalen Fassung verglichen und erneut mit Lean 4.19.0 und Std kompiliert. Die drei Prüfprotokolle im Archiv nennen die verwendeten Standardaxiome. Die Dichteberechnung und die numerischen Tabellen wurden gesondert geprüft.

Das Python-Programm check.py speichert die früheste Besuchszeit je Wert über alle jeweils kleineren Starts. Bei den 524 167 ungeraden Starts von 243 bis 1 048 575 fand es 455 862 Treffer im ersten Fenster und 24 546 weitere durch die Erweiterung. Das C++-Programm scan.cpp nutzt die Paritätssuche aus Archiv 2873799. Das Kontrollprogramm audit.py zählt die ersten 108 Bandgrenzen bis einschließlich 995 327 unabhängig nach und überprüft die Formel für die ersten 500 Exponenten.

Im entpackten Archiv mit Bash, Lean 4.19.0, GNU C++ und Python 3 ausführen. Die Assertions müssen aktiviert sein.

~~~
ulimit -s 65536
export LEAN_PATH=.
for f in CollatzExact CollatzSingle CollatzBands CollatzLag CollatzRepair CollatzForest CollatzRamp CollatzFold CollatzFourth CollatzDelay
do
  lean -j1 -s65536 -o "$f.olean" "$f.lean" || exit 1
done
python3 check.py > check-new.csv
cmp check.csv check-new.csv
g++ -std=c++17 -O3 -Wall scan.cpp -o scan
./scan > scan-new.csv
cmp scan.csv scan-new.csv
python3 audit.py
~~~

**Was offen ist.** Die Rückführung für $4^r-1$ setzt keine Konvergenz voraus. Um daraus das Erreichen der 1 abzuleiten, muss die kleinere Bahn selbst konvergieren. Für die übrigen Kandidaten fehlt ein Beweis, dass sie überhaupt eine kleinere Bahn treffen. Die unendliche Gegenfamilie verlangt längere Zeitfenster oder einen anderen Ansatz.
