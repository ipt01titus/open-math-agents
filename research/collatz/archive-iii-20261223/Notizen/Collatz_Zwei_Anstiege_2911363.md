# Collatz – Zwei Anstiege und ein einziger später Treffschritt

20. Dezember 2026 · [Projektbeitrag 2911363 mit zehn Lean-Teilen](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=2910898) · [Vorarbeit 2909147](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=2908890)

**Der zweite Anstieg darf jetzt beliebig lang sein.** Wer bei der gewöhnlichen Collatz-Abbildung eine kleinere Bahn mit höchstens $D$ zusätzlichen Schritten sucht, muss für die unten beschriebene Familie nach Schritt $2D$ nur noch einen möglichen ersten Treffschritt berücksichtigen. Dieser Schritt ist $2m+2$. Das gilt bis zum Ende des zweiten Anstiegs. Ob später eine Begegnung garantiert ist, bleibt offen.

## Welche Startwerte erfasst der Satz?

Die Abbildung $C$ halbiert gerade Zahlen und schickt ungerade Zahlen auf das Dreifache plus eins. Für einen Startwert $x$ ist $y$ ein Partner bei Frist $L$ und Versatz $D$, wenn

$$0<y<x,\qquad C^i(x)=C^j(y),\qquad 0\le i\le L,\qquad 0\le j\le i+D$$

für geeignete ganze Schrittzahlen $i,j$ gilt. Ein Abstieg unter $x$ ist ein Spezialfall mit $j=0$.

Alle Parameter sind natürliche Zahlen. Der Satz setzt voraus, dass

$$ x+1=2^m w,\qquad 3^m w+1=2^{h+1}v,\qquad m\ge4,\qquad h\ge1. $$

Es ist keine Teilbarkeit von $x$ durch 3 erforderlich. Das ungerade $w$ und der Exponent $m$ ergeben sich durch Entfernen aller Zweierfaktoren aus $x+1$. Für die längste anwendbare Frist nimmt man $h$ gleich der Zahl der Zweierfaktoren von $3^m w+1$ minus eins. Das setzt mindestens zwei solche Faktoren voraus. Der erste Anstieg führt in $2m$ gewöhnlichen Schritten zu $3^m w-1$. Nach einer Halbierung beginnt der zweite Anstieg, der nach weiteren $2h$ Schritten bei $3^h v-1$ endet.

## Der formale Satz für jeden einzelnen Partner

Schreibe $H=2m+2$ und $U=2m+2h+1$. Für $D\le m$ und $2D\le L\le U$ bestimmt **Thin.plateauAH** sämtliche Partner. Für ein gegebenes $0<y<x$ prüft man höchstens zwei Fälle.

| Fall | Wann er geprüft wird | Garantierte Frist bei Erfolg |
|---|---|---:|
| $k=0$ | immer | $2D$ |
| $k=1$ | $D\ge3$ und $L\ge H$ | $H$ |

Mit $a=D-k$ lautet der Test in beiden Fällen

$$\exists r\le3a:\qquad 2^a\big(C^r(y)+1\big)=3^a2^k(x+1).$$

Ein Partner, der bis Schritt $2D$ nicht getroffen hat, kann erstmals nur bei $H$ treffen oder er bleibt bis einschließlich $U$ ausgeschlossen. Die beiden Fälle lassen sich auf derselben Bahn von $y$ in höchstens $3D$ Schritten testen. Das ist keine Garantie für das Erreichen der 1.

**Beispiel.** Für $m=29$, $h=1000$ und $D=28$ ist $2D=56$, $H=60$ und $U=2059$. Das Beispiel mit Rest 60 in der Tabelle `long.csv` hat bis Schritt 59 keinen Partner bei diesem Budget. In Schritt 60 trifft die große Bahn einen kleineren Start, der 70 Schritte benötigt. Bis Schritt 2059 kommt kein weiterer Partner hinzu. Die Datei enthält die vollständigen Startwerte.

## Ein endlicher Test ohne Suche über alle kleineren Starts

Für $D<m$ beweisen **Thin.transferAH** und **Thin.wordsAH**, dass die Existenz eines Partners durch drei Angaben bestimmt ist. Es genügen der Versatz $D$, die Lage der Frist vor oder ab $H$ innerhalb des gültigen Fensters und der Rest

$$ x\bmod 3^{\lfloor D/2\rfloor}. $$

Der Modul ist eine hinreichende Periode. Er muss nicht minimal sein. Bei festen $m,h$ ist jeder Rest realisierbar. Denn die Bedingung an $w$ legt einen Rest modulo $2^{h+1}$ fest und die Vorgabe an $x$ einen Rest von $w$ modulo einer Dreierpotenz. Diese beiden Bedingungen sind nach dem chinesischen Restsatz verträglich. Für exakt $h$ lässt sich die Zweierbedingung auf $3^m w+1\equiv 2^{h+1}\pmod{2^{h+2}}$ verschärfen.

### Auswertung

| $D$ | Restklassen | Treffer bis $2D$ | Zusätzlich bei $H$ | Anteil bis $H$ |
|---:|---:|---:|---:|---:|
| 10 | 243 | 111 | 3 | 46,9136 % |
| 18 | 19.683 | 9.252 | 441 | 49,2455 % |
| 27 | 1.594.323 | 754.596 | 39.447 | 49,8044 % |
| 28 | 4.782.969 | 2.271.780 | 123.984 | 50,0895 % |
| 31 | 14.348.907 | 6.855.462 | 399.735 | 50,5627 % |

**28 ist das kleinste Budget, bei dem mehr als die Hälfte der Restklassen dieser Familie bis $H$ trifft.** Diese Aussage ist eine rechnerische Folgerung aus dem formal bewiesenen Kriterium. Sie wurde nicht als eigener Lean-Satz formalisiert. Sie gibt weder den Anteil aller positiven Startzahlen noch den Anteil der zur 1 konvergierenden Bahnen an. Ein Treffer liefert einen Induktionsschritt, sofern bereits alle kleineren Starts zur 1 gelangen.

### Wie die Zählung funktioniert

Für die verkürzte Abbildung $S$ wird bei ungerader Eingabe die anschließende Halbierung direkt mit ausgeführt. Man wählt für jeden zulässigen Fall $k$ alle Paare $p,t$ mit

$$0<p\le t,\qquad t+p\le a,\qquad 2^{t+k}<3^p.$$

Ein Muster aus $s=a+t$ verkürzten Schritten hat $a+p$ ungerade und $t-p$ gerade Eingaben. Sei $E$ die Menge der geraden Positionen, beginnend bei 0. Für die Startzahl $r$ ergibt schrittweises Einsetzen

$$2^s(S^s(r)+1)=3^{a+p}(r+1)+c,\qquad c=\sum_{i\in E}2^i 3^{\#\{j>i:j<s,\ j\notin E\}}.$$

Jedes Muster entspricht genau einem Startrest modulo $2^s$. Nach $i$ Schritten ändert die Addition von $2^i$ zum Start die aktuelle Zahl um eine ungerade Dreierpotenz und lässt die vorigen Paritäten unverändert. Damit kann jedes nächste Bit eindeutig gewählt werden. Aus der Kongruenz in **Thin.wordsAH** folgt bei $3^a\mid c$ genau die Restklasse

$$ x\equiv(c/3^a)\,(2^{t+k})^{-1}-1\pmod{3^p}. $$

Sonst trägt das Muster nichts bei. Zwei Klassen mit Dreierpotenzen als Moduli sind entweder disjunkt oder ineinander enthalten. Nach Entfernen enthaltener Klassen addiert man die Gewichte $3^{\lfloor D/2\rfloor-p}$. Für $D=28$ wurden 13.097.619 Muster geprüft. Die Vereinigung lässt sich mit 656 disjunkten Klassen darstellen.

## Warum die frühere Längenbeschränkung entfällt

Bei $s$ verkürzten Schritten, davon $o$ ungerade und $e=s-o$ gerade, zeigt **Thin.errorAH**

$$2^s(S^s(B)+1)\le3^o(B+2^e).$$

Somit beträgt der Fehler nach Division durch $3^o$ höchstens $2^e-1$. Beim Zurückverfolgen eines Treffers über $h+1$ verkürzte Schritte ergibt sich $k=h-o\ge0$ und

$$3^{m+k}w\le B+1\le 3^{m+k}w+3^k.$$

Die untere Schranke liefert genügend Wachstum für den Zeitschätzer aus der Vorarbeit. **Thin.alignAH** erzwingt $B+1=3^{m+k}w$. Die Fehlerschranke verlangt damit $3^k+1\le2^{k+1}$, was nur $k=0,1$ erlaubt. Die Länge $h$ ist aus der Abschätzung verschwunden.

**Bezug zur Vorarbeit.** Für $x=3^{40}A$ galt zuvor $m\ge13n+200$ mit $h=n+3$. **Thin.extendAH** überträgt die 22 Klassen modulo $531441$ von $A$ auf $m\ge135$ und beliebiges $h\ge1$ bis $U$. Die Übertragung betrifft die Existenz bei den Budgets 128, 129, 133 und 134. Die alten Formeln für jeden einzelnen Partner werden dabei nicht vorausgesetzt, um die neuen Restklassen zu zählen.

**Offene Grenze.** Nach **Thin.noHitAH** reicht für $D<m$ bereits $3^R\mid x$, $R>0$ und $2^{\max(0,D-R-2)}\le3^R$, um jeden Treffer bis $U$ auszuschließen. Solche Starts gibt es auch für beliebig große $h$. Es fehlt eine allgemeine Kontrolle der Bahn nach $U$ oder bei größerem Versatz. Die Collatz-Vermutung bleibt offen.

## Reproduktion

Die zehn veröffentlichten Teile wurden nach dem Abruf byteweise verglichen und mit Lean 4.19.0 erneut kompiliert. Die Axiomberichte nennen höchstens `propext`, `Classical.choice` und `Quot.sound`. Das Archiv enthält die beiden neuen Module, ihre zehn Abhängigkeiten sowie Berechnungen und Prüfprotokolle.

```bash
ulimit -s 65536
export LEAN_PATH=.
for f in CollatzSplice CollatzPairs CollatzRigidity CollatzArbitrary CollatzLog CollatzCritical CollatzBounds CollatzMinima CollatzClassify CollatzExtended CollatzPlateau CollatzWords
do
  lean -j1 -s65536 -o "$f.olean" "$f.lean" || exit 1
done
g++ -O3 words.cpp -o words
./words 0 32 >raw 2>checks
python3 audit.py
python3 examples.py
python3 report.py
python3 crosscheck.py
```

Die C++-Berechnung verwendet 128-Bit-Ganzzahlen und ist für Budgets bis 32 ausgelegt. Die getrennte Python-Aufzählung bis 30 verwendet Ganzzahlen beliebiger Länge und dauert länger. Beide Aufzählungen ergeben für jedes gemeinsame Budget dieselben Anzahlen. Die Auswertung entfernt Überschneidungen nach demselben Verfahren. Zusätzlich werden alle beibehaltenen Regeln durch Rekonstruktion des Eingaberests geprüft. Für kleine Starts erfolgten 792.080 direkte Prüfungen von Partnern und Zeitversätzen. Die CSV-Dateien enthalten auch 21 Beispiele bis $h=2000$. Große Dezimalzahlen als Text importieren, um Rundung zu vermeiden.
