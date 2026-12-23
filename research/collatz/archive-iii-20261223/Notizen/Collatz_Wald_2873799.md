# Collatz – Wann eine kleinere Bahn rechtzeitig erreichbar ist

19. Dezember 2026 · [Projektboard mit den sechs Lean-Beiträgen und Zusammenfassung 2873799](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=2873549)

**Teilergebnis.** Für alle Zahlen, die der unten definierte Filter aussortiert, ist jetzt eine garantierte Frist für das Treffen einer kleineren Startbahn bewiesen. Für die verbleibenden Zahlen ist genau diese kurze Frist im Allgemeinen falsch. Eine unendliche Familie belegt die Grenze. Ob jede verbleibende Zahl überhaupt irgendwann eine kleinere Startbahn trifft, bleibt offen.

## Ziel und Zählweise

Die [Lean-Aufgabe](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Wikipedia/CollatzConjecture.lean#L53) verlangt einen Besuch bei 1 für jeden positiven Start. Der gewöhnliche Schritt $C$ halbiert eine gerade Zahl und ersetzt eine ungerade Zahl $x$ durch $3x+1$. Die erste Besuchszeit $\tau(x)$ verwenden wir nur dort, wo sie existiert. Es gilt $\tau(1)=0$. Der [verkürzte Schritt](https://www.erdosproblems.com/1135) $S$ halbiert nach dem ungeraden Schritt sofort mit. Er überspringt nur einen Wert über 1. Beide Varianten haben dieselbe Aussage über das Erreichen der 1.

## Welche Startwerte brauchen eine eigene Begründung?

Setze $B_k=27(9+(k\bmod 9))\,2^{\lfloor k/9\rfloor}$. Die Grundstufe enthält die Zahlen 1 bis 242. Zu jedem $x\ge243$ gehört genau ein $k$ mit $B_k\le x<B_{k+1}$. Die Stufe von $x$ ist dann $k+1$. Schreibe $h=\lfloor k/9\rfloor$ und zähle mit $o_i$ die ungeraden Eingaben der ersten $i$ verkürzten Schritte ab $x$.

Der Filter aus den Vorarbeiten 2869017 und 2871532 behält $x$ genau dann, wenn $x\bmod9\in\{0,1,3,6,7\}$ und für **jedes** $0\le i\le h$ gilt

$$
8\cdot2^i\,9^{\lfloor i/3\rfloor}<9\cdot3^{o_i}\,10^{\lfloor i/3\rfloor}.
$$

Diese Kandidaten und alle Werte der Grundstufe heißen im Folgenden Wurzeln. Der Ausdruck beschreibt ihre Rolle in der Rechnung. Eine Wurzel kann durchaus mit einer kleineren Bahn zusammenlaufen.

### Die garantierte Frist

Für jedes aussortierte $x$ findet man laut **meetingQ** ein $0<y<B_k$ und Zeiten $a,j$ mit

$$
C^a(x)=C^j(y)>4,\qquad 0\le a\le\lfloor8h/5\rfloor,\qquad 0\le j\le5.
$$

Die Frist hängt allein von $x$ ab. Die Konstruktion braucht keine Konvergenzannahme.

* Bei $x\bmod3=2$ erreicht $y=(2x-1)/3$ den Wert $x$ nach zwei gewöhnlichen Schritten. Bei $x\bmod9=4$ braucht $y=(8x-5)/9$ fünf Schritte. In beiden Fällen ist $a=0$.
* Andernfalls verwende den ersten fehlgeschlagenen Test $i$ und $y=S^i(x)$. Das frühere Lemma **dropB** gibt $y<B_{k-\lfloor i/3\rfloor}$. Nun ist $a=i+o_i$ und $j=0$. Das neue Lemma **rateTime** liefert $5o_i<3i$. Zum Beweis setze $d=\lfloor i/3\rfloor$. Dann gilt $(8\cdot2^i9^d)^5<(9\cdot10^d)^5\,3^{3i}$. Für $i=0,1,2$ prüft man direkt und für den Schritt um drei verwendet man $72^5<10^5\,3^9$. Der fehlgeschlagene Test liefert die Gegenabschätzung mit $3^{5o_i}$ anstelle von $3^{3i}$.

**reduceQ** beweist die Äquivalenz zwischen der Collatz-Vermutung und der Aussage, dass jede Wurzel oberhalb der Grundstufe irgendwann eine kleinere positive Startbahn trifft. Für die Rückrichtung verwendet man starke Induktion über $x$. Auch wenn die kleinere Bahn bereits bei 1 war, besucht sie über den Zyklus $1,4,2,1$ die 1 erneut. Die Grundstufe ist in Lean abgedeckt.

### Warum das kurze Zeitfenster scheitert

Für $r\ge1$ und $x=4^r-1$ beweist **barrierQ** die strikte Trennung

$$
\forall\,0<y<x,\quad\forall\,0\le a\le4r-2,\quad\forall\,0\le j\le5,\qquad C^a(x)\ne C^j(y).
$$

Beispielsweise trifft die Bahn von 255 in den Schritten 0 bis 14 keine der 254 kleineren positiven Bahnen in deren Schritten 0 bis 5. Für $x\ge243$ folgt aus der Frist und dieser Trennung, dass alle Zahlen der Familie Wurzeln sind (**forcedRootQ**). Der Satz schließt längere Begegnungen ausdrücklich nicht aus.

**Beweisidee.** Die Zahl $x$ ist durch 3 teilbar. Jeder Vorgänger eines Vielfachen von 3 entsteht durch Verdopplung, daher kann kein kleinerer Start $x$ erreichen. Betrachte nun zwei aufeinanderfolgende ungerade Werte $z,v$ mit $2v=3z+1$ und $y<z$. Angenommen, die Bahn von $y$ meidet $z$ durch Schritt 6. Ein Besuch von $v$ erfordert unmittelbar zuvor $2v$. Zwei Schritte davor müsste man bei $z$ oder $4v$ sein. Ersteres ist ausgeschlossen, Letzteres ist größer als $6z$ und in höchstens vier Schritten ab $y$ unerreichbar. Ein Besuch nach null oder einem Schritt scheidet ebenfalls aus. Also meidet die Bahn auch $v$ durch Schritt 6 und den Zwischenwert $2v$ durch Schritt 5. Wegen $x+1=2^{2r}$ kann man das Argument $2r-1$ Mal wiederholen. In Lean ist der Parameter von **barrierQ** um eins kleiner als das hier verwendete $r$.

## Wie sich das Maximum ohne vollständige Tabelle bestimmen lässt

Verbinde jedes aussortierte $x$ mit seinem früheren Wert $y$ aus der Konstruktion. Wir nennen $y$ den Elternknoten und seine Stufe $b$. Wenn $\tau(y)$ existiert, existiert auch $\tau(x)$. Das neue Lemma **edgeTimeQ** beweist

$$
5\tau(x)-24(k+1)\le5\tau(y)-24b-9.
$$

Bei den beiden direkten Vorgängern sinkt die Laufzeit. Im anderen Fall gelten $b\le k-\lfloor i/3\rfloor$ und $5(i+o_i)+9\le24(\lfloor i/3\rfloor+1)$. Der Treffpunkt über 4 verhindert, dass die Rechnung eine zusätzliche Runde im Zyklus nach dem ersten Besuch bei 1 mitzählt.

Für die um $24b$ korrigierte fünffache Laufzeit genügt es somit, eine nichtnegative Obergrenze an den Wurzeln nachzuweisen (**tiltQ**). Für die gewöhnliche Laufzeit können Nachkommen länger brauchen. Prüft man ein Zeitlimit $L$ bis Stufe $K$, darf man hinter einem geprüften Knoten $(y,b)$ alle weiteren Verzweigungen weglassen, sobald

$$
5\tau(y)+24(K-b)\le5L+9.
$$

Dann erfüllen sämtliche echten Nachkommen bis Stufe $K$ das Limit (**pruneQ**). Das Lemma **forestQ** beweist beide Richtungen des so verkürzten Tests. Alle positiven Starts unter $B_K$ erreichen bis Schritt $L$ die 1 genau dann, wenn die Wurzeln und alle erforderlichen Nachkommen den Test bestehen.

Die Implementierung wählt $L$ als größte gemessene Wurzelzeit. Sie speichert im ersten Durchlauf das Maximum jeder Stufe. Im zweiten Durchlauf prüft sie nur Stufen, deren Maximum die Ausschlussregel verfehlt. Für die weitere Suche erzeugt sie mögliche Kinder durch zwei oder fünf gewöhnliche Schritte und durch die Umkehrzweige $2z$ sowie $(2z-1)/3$ für $z\bmod3=2$. Sie prüft die Kantenbedingungen und behält das größte gefundene Ergebnis. Ein unverändertes $L$ genügt, weil jeder übersprungene Wert bereits durch diese untere Schranke für das Gesamtmaximum gedeckt ist.

## Unabhängige Kontrolle

| $K$ | Letzter Start | Kandidaten zusätzlich zur Grundstufe | Größte Wurzelzeit | Gesamtmaximum | Beispielstart für das Maximum |
|---:|---:|---:|---:|---:|---:|
| 144 | 15 925 247 | 598 725 | 685 | 704 | 15 733 191 |
| 171 | 127 401 983 | 3 740 580 | 949 | 949 | 63 728 127 |
| 180 | 254 803 967 | 6 904 980 | 950 | 956 | 226 588 897 |
| 189 | 509 607 935 | 13 233 780 | 950 | 964 | 268 549 803 |
| 198 | 1 019 215 871 | 24 915 465 | 986 | 986 | 670 617 279 |

Bei allen 182 verglichenen Grenzen stimmte das Maximum mit einer vollständigen Enumeration überein. Bei 41 Grenzen lag das Gesamtmaximum höher als die größte Wurzelzeit. Die größte Abweichung betrug 19 Schritte. Die Grenzen sind ineinander verschachtelt. Es handelt sich nicht um 182 unabhängige Stichproben.

Bei $K=198$ wurden nach dem ersten Durchlauf 2 196 647 Wurzeln nochmals geprüft. 203 davon erforderten eine Suche unter ihren Nachkommen. Diese umfasste 707 784 untersuchte Knoten der Rückwärtssuche und insgesamt 505 gültige Übergänge. Diese Zahlen sind Arbeitszählungen des Programms. Die Rückwärtssuche betrachtet auch verworfene Möglichkeiten.

**Prüfumfang.** Lean 4.19.0 mit Std prüfte die Sätze und ihre Abhängigkeiten. Die sechs vom Projektboard zurückgelesenen Teile ergaben zusammen denselben Quelltext wie die lokale Fassung und kompilierten erneut. Das Prüfprotokoll nennt die verwendeten Standardaxiome. Die C++-Programme und die konkreten Tabellenwerte sind separat nachgerechnet und nicht in Lean zertifiziert. Der Lauf ist eine Verfahrenskontrolle und beansprucht keinen neuen Reichweitenrekord.

## Reproduktion aus dem entpackten Archiv

Vorausgesetzt sind Bash, Lean 4.19.0, GNU C++ mit 128-Bit-Ganzzahlen und Python 3. Die Vergleichsrechnung läuft über alle positiven Startwerte bis einschließlich 1 019 215 871. Die Programme enthalten Abbruchprüfungen für den untersuchten Bereich. Sie sind keine beliebig skalierbaren Konvergenztests. Die Assertions müssen aktiviert bleiben.

~~~
ulimit -s 65536
export LEAN_PATH=.
for f in CollatzExact CollatzSingle CollatzBands CollatzLag CollatzRepair CollatzForest
do
  lean -j1 -s65536 -o "$f.olean" "$f.lean" || exit 1
done
g++ -O3 -Wall -std=c++17 sparse.cpp -o sparse
g++ -O3 -Wall -std=c++17 direct.cpp -o direct
./sparse $(seq 1 180) 189 198 > sparse-neu.csv
./direct > direct-neu.csv
cmp sparse.csv sparse-neu.csv
cmp direct.csv direct-neu.csv
python3 validate.py
~~~

Die schnelle Rechnung arbeitet mit einer Sprungtabelle für 11 Bits. Die Vollzählung benutzt stattdessen die Zahl der abschließenden Nullbits und einen festen Zwischenspeicher für kleine Startwerte. Das Python-Skript kontrolliert die Kandidatenzahlen mit einer separaten Zählung zulässiger Paritätsfolgen, vergleicht die Maxima und rechnet die jeweiligen Zeugen mit gewöhnlichen Einzelschritten nach.

**Offene Aufgabe.** Für beliebige Wurzeln fehlt weiterhin ein Beweis, dass sie eine kleinere Startbahn erreichen. Eine mögliche Erweiterung muss der kleineren Bahn mehr als fünf Schritte erlauben oder die Frist auf der größeren Seite für die gezeigte Familie verlängern. Für keine der beiden Erweiterungen liegt hier eine allgemeine Treffergarantie vor.
