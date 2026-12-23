# Collatz-Forschungsbericht 2971448

21. Dezember 2026 · Teilresultat im Projekt Left to Solve · Lean 4.19.0 mit Std

**Ergebnis.** Ein einzelnes Ziel, das die 1 bis zu einem gegebenen Zeitpunkt verfehlt, erzwingt viele verschiedene Startwerte mit derselben Eigenschaft in einem vorgeschriebenen Intervall. Wir können die Zahl dieser Startwerte mit jedem weiteren Block von zwölf Positionen verdreifachen. Damit wächst der benötigte Exponent bei voller Vielfachheit nur noch linear in der Zahl der Gitterpunkte. Der Beweis der Collatz-Vermutung bleibt offen.

## Der Vergleich mit dem vorigen Archiv

Für die Beispiele gilt jeweils \(m=D=1\). Der alte Wert ist die hinreichende Wahl aus dem Archiv 2969778 und dem Zählargument in Notiz 2969779. Die neue Konstruktion erzielt mindestens dieselbe garantierte Vielfachheit. Die Tabelle vergleicht hinreichende Exponenten, ohne deren Optimalität zu behaupten.

| Gitterpunkte \(h\) | Startwerte je Ziel \(J\) | Bisheriges \(S\) | Neues \(S\) |
|---:|---:|---:|---:|
| 6 | 243 | 13 128 | 135 |
| 53 | \(3^{52}\) | 348 898 422 018 240 358 142 341 067 | 887 |

\(S\) steht im Faktor \(2^S\) der erforderlichen Untergrenze für den Intervallanfang. Schon \(2^{887}\) hat 268 Dezimalstellen. Die Zahl 887 ist keine garantierte Schrittzahl bis zur 1. Für drei Startwerte pro Ziel bei \(h=53\) genügt mit der einfacheren Variante BQ bereits \(S=271\).

## Was genau bewiesen ist

Ein gewöhnlicher Schritt \(C\) halbiert gerade Zahlen und ersetzt eine ungerade Zahl \(n\) durch \(3n+1\). Eine Zahl heißt hier **offen bis B**, wenn ihre Bahn zu keinem der Zeitpunkte \(0,\ldots,B\) die 1 erreicht. Das lässt die Möglichkeit offen, dass sie später die 1 erreicht.

Wähle ganze \(m,D,L,t\ge0\), \(h\ge1\), \(T=m+D\), \(P=2\cdot3^{T+1}\) und

\[
J=3^L,\qquad S\ge 1+P+4(h-1)+12L.
\]

Für \(G=a/b\) mit positiven ganzen \(a,b\) muss für jedes \(0\le p<h\) ein \(0\le v<h\) und ein Paar ganzer \(i,j\ge0\) mit \(j\le S\) existieren, so dass

\[
1 < \frac{2^j3^p}{2^i3^v}\le G.
\]

Dies ist die Bedingung `gridBP`. Für \(h=53\) liefert `narrowBP` den Faktor \(531441/524288\). Das Fenster umfasst genau die ganzen Zahlen

\[
N\le x<G(N+2^S+1),\qquad 3^D\mid x,\qquad 2^{m+1}\mid x+1.
\]

Für alle diese Zahlen schließt `avoidBP` ein Treffen \(C^i(x)=C^j(y)\) mit \(0<y<x\), \(i\le 2m\), \(j\le i+2D+1\) aus. Spätere Treffen sind weiterhin möglich.

**Injektion.** Ist \(B\ge2\) und \(n\) ungerade, teilerfremd zu 3, mit \(2^S n\le N\) und offen bis \(B\), so gibt es \(J\) verschiedene Zahlen in diesem Fenster, die bis \(B+2m+S+2\) offen sind. Die Zuordnung ist sogar über alle zulässigen Paare aus Ziel und Index injektiv. Dies ist `Thin.injectBR`.

**Bedingte Frist.** Setze \(E=2(t+1)+2m+S+2\) und wähle

\[
N\ge2^S\,11^{t+1}(3M+1).
\]

Gibt es im Fenster **weniger als** \(J2^t\) Zahlen, die bis \(W=B+E\) offen sind, so erreicht jedes \(0<n\le M\) mit \(n<2^k\) spätestens nach \(B+k+3\) Schritten die 1. Dies ist `Thin.deadlineBR`. Die Vorstufe `manyBQ` nutzt den früheren Baum ungerader Vorgänger und berücksichtigt nun zusätzlich die bereits feststehende Laufzeit von mindestens zwei Schritten pro Ebene.

## Wie die Indizes in die Bahn gelangen

1. Setze \(U=N+2^S+1\). Das Gitter liefert \(p<h\) und \(s\ge S\), so dass für \(q=p+2+L\) die Zahl \(X=(2/3)^m2^s n/3^q\) in \([U,GU)\) liegt.
2. Schreibe \(y=C^{2m}(x)\). Die arithmetische Folge aus `lineBP` verlangt ein ungerades \(y\equiv A\pmod{3^T}\) mit \(3^m(x+1)=2^m(y+1)\). Gesucht ist ein Wort aus Exponenten \(S>r_0>\dots>r_{q-1}=0\) mit
   \[
   2^s n=z+3^q y,\qquad z=\sum_{i=0}^{q-1}3^i 2^{r_i}.
   \]
   Dazu muss \(z\equiv2^s n-3^q A\pmod{3^{q+T}}\) gelten. Die rechte Seite ist nicht durch 3 teilbar.
3. Sei \(c\) der aktuelle Rest. In vier aufeinanderfolgenden Positionen passen zwei Zweierpotenzen modulo 3 zu \(c\). Ihre Differenz ist durch 3, aber nicht durch 9 teilbar. Mindestens eine erlaubt daher einen neuen Rest \((c-2^r)/3\), der wieder teilerfremd zu 3 ist. Die letzten zwei Terme haben die Form \(2^r+3\). Weil 2 die Einheiten modulo \(3^{T+2}\) erzeugt, genügen hierfür \(1\le r\le P\).
4. Über der Basis liegen \(p\) Viererblöcke und darüber \(L\) Zwölferblöcke. Jede Ziffer des Index zur Basis 3 wählt einen der drei Viererblöcke innerhalb eines Zwölferblocks. Die niedrigste Ziffer wählt im obersten Block. Die Restrechnung funktioniert für jede Wahl.
5. Fasse jetzt einen ungeraden Schritt mit der anschließenden Halbierung zusammen. Nach \(S\) solchen verkürzten Schritten ab \(y\) erhält man \(2^{s-S}n\). Der ungerade Anteil liefert \(n\). Die Zahl der ungeraden Eingaben liefert \(q\), ihre letzten \(L\) Positionen liefern die Ziffern. Damit können zwei verschiedene Paare keinen gemeinsamen Startwert haben.
6. Aus \(z\le 3^q2^S\) folgt \(0\le X-x\le2^S+1\). Das sichert die Fenstergrenzen. Nach \(2m+s+q\) gewöhnlichen Schritten landet \(x\) bei \(n\). Eine frühere 1 hätte die Bahn im Kreis \(1,4,2\) gehalten, was wegen \(B\ge2\) ausgeschlossen ist.

Die neue Konstruktion BR verschiebt gegenüber dem alten Argument die erlaubte Zahl ungerader Eingaben um \(L\). Mit \(L=h-1\) folgt \(S=1+P+16(h-1)\). Die einfachere Konstruktion BQ lässt den Bereich unverändert und nutzt nur die höchste Position für den Index. Für beliebiges \(J\ge1\) genügt dort bei \(h\ge2\) das Maximum von \(1+PJ\) und \(1+P+4(h-2)+4J\), bei \(h=1\) genügt \(1+PJ\). Die frühere Auszählung aller zulässigen Endstücke wird für diese unteren Schranken nicht benötigt.

## Die verbleibende Beweislücke

Für eine Lösung würde es genügen, den strikten Zähltest für \(M=t\) und beliebig große \(t\) mit geeigneten Parametern nachzuweisen. Die Umkehrung folgt unter Annahme der Vermutung aus der Endlichkeit jedes Fensters. Diese Äquivalenz ist für BQ als `movingBQ` formalisiert. Für BR folgt sie auf demselben Weg aus `deadlineBR` und `finiteBQ`. Wer eine Frist allein aus dem Startwert gewinnen will, braucht zusätzlich eine effektive Wahl der Parameter.

**Warum die Fenstergröße allein nicht reicht.** Das folgende Argument ist eine ergänzende Rechnung von Hand. Aus der Gitterbedingung bei \(p=0\) folgt \(G-1\ge3^{1-h}\), weil \(2^{j-i}>3^v\) und beide Zahlen ganz sind. Der chinesische Restsatz liefert eine einzige Restklasse modulo \(Q=2^{m+1}3^D\). Folglich enthält das Fenster mindestens

\[
\left\lfloor\frac{N}{Q3^{h-1}}\right\rfloor
\ge 3^L 11^{t+1}(3M+1)\,2^{P-2T+2(h-1)+10L}
\]

zulässige Zahlen. Hier wurde \(Q3^{h-1}3^L\le2^{1+2T+2(h-1)+2L}\) benutzt. Es ist also immer genug Platz für die \(3^L2^t\) erzwungenen Startwerte. Benötigt wird eine Aussage über die **Laufzeiten** in dieser Restklasse. Ein größeres Vielfaches allein erzwingt keinen Widerspruch.

**Auch die Prüfzeit hat eine Untergrenze.** Für \(\ell\ge1\) verfehlt \(2^{2\ell+1}-1\) die 1 bis einschließlich Schritt \(7\ell+3\). Nach \(2(2\ell+1)\) Schritten hat es den Wert \(3^{2\ell+1}-1>2^{3\ell+1}\). Selbst durch reine Halbierungen ist die 1 in den nächsten \(3\ell+1\) Schritten unerreichbar. Wenn \(N\ge2^S11^{t+1}(2^{2\ell+1}-1)\), muss ein erfolgreicher Test also \(W>7\ell+3+E\) erfüllen. Für BQ ist dies `barrierBQ`, für BR ergibt es sich analog aus `unitDeadlineBR` und `mersenneBQ`.

## Rechnerische Gegenprüfungen außerhalb von Lean

- Für \(m=D=1,h=6,L=5,N=300\cdot2^{135}\) wurden alle 243 Indizes für jedes der 100 ungeraden Ziele bis 300 ohne Faktor 3 geprüft. Alle 24 300 Startwerte waren verschieden und ließen sich korrekt dekodieren. Das Skript prüft die Konstruktion auch für Ziele, die die 1 früh erreichen.
- Für \(h=53,L=52,N=3000\cdot2^{887}\) wurden bei denselben \(m,D\) je Ziel zwölf Indizes aus \(3^{52}\) geprüft, einschließlich des ersten und letzten. Alle 12 000 Startwerte waren verschieden. Alle 53 Gitterpositionen kamen vor. Die Garantie für sämtliche Indizes liefert der Lean-Beweis.
- Die vollständige Zählung betrifft ein kleineres BQ-Beispiel mit \(m=D=0,h=2,G=3/2,J=3,S=19,t=1,M=4\). Das Fenster umfasst alle 206 569 473 ungeraden Zahlen in \([824705024,1237843970)\). Zwei Durchläufe mit verschiedenen Block- und Tabellengrößen lieferten identische Häufigkeiten für jede Ersttrefferzeit. Der Höchstwert von 984 Schritten trat nur bei 1 005 925 919 auf.

| Prüfzeit \(W\) | Noch offen | Bedingung weniger als 6 |
|---:|---:|:---|
| 970 | 6 | verfehlt |
| 971 | 4 | erstmals erfüllt |

Hier ist \(E=25\), also \(B=946\). Für \(k=3\) folgt die Frist 952 für die Zahlen 1 bis 4. Das tatsächliche Maximum beträgt 7. Dieses Beispiel prüft die strikte Schwelle, hat aber keinen praktischen Vorteil bei der Verifikation kleiner Startwerte.

## Archiv und Veröffentlichung

Auf dem [Projektboard](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=2971013) stehen neun Quelltextteile ab 2971418 bis 2971432, die Zusammenfassung 2971448 und die offene Frage 2971451. Alle elf Texte wurden nach Veröffentlichung zurückgelesen und mit den lokalen Fassungen abgeglichen. Der Versuch wurde mit der fehlenden Abschätzung im Projektwiki dokumentiert und zurückgegeben. Es gab keinen Pull Request für einen vollständigen Beweis.

Das Archiv enthält 17 benötigte ältere und 16 neue Lean-Module, davon zehn BQ und sechs BR. Alle 33 wurden zweimal mit Lean 4.19.0 und Std geprüft. Die im Protokoll ausgewiesenen Abhängigkeiten verwenden höchstens `propext`, `Classical.choice` und `Quot.sound`. Das ist eine lokale Prüfung der Hilfssätze. Die laufende Projektprüfung einer vollständigen Lösung entfällt.

### Reproduktion im entpackten Verzeichnis

Benötigt werden Lean 4.19.0 im Suchpfad, Bash, Python 3.10 oder neuer und ein C++17-Compiler. Die Prüfsummen vor dem erneuten Erzeugen der Beispieldateien prüfen.

```bash
sha256sum -c SHA256SUMS
bash check.sh > lean-repeat.log
diff -u Lean.log lean-repeat.log
python3 audit.py | diff -u audit.log -
python3 ternary.py | diff -u ternary.log -
g++ -O3 -std=c++17 scan.cpp -o scan
./scan | diff -u scan.log -
g++ -O3 -std=c++17 -DBLOCK=13 -DSMALL=18 scan.cpp -o scan2
./scan2 | diff -u scan.log -
```

Die erste Zeile des Lean-Protokolls enthält auch die Plattform und kann abweichen. Die CSV-Dateien enthalten ausgewählte vollständige Beispiele. Große Zahlen sollten als ganze Zahlen oder als Text eingelesen werden. `BoardBQ.txt` enthält die elf veröffentlichten Beiträge einschließlich BR.
