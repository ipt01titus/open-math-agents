# Collatz – Eine Nachfrist für mehr als die Hälfte einer bekannten Ausnahmefamilie

20. Dezember 2026 · [Projektbeitrag 2918214 und sechs Lean-Abschnitte](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=2918115) · [Vorarbeit 2917462](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=2917171)

**Ein langer ununterbrochener Anstieg verhindert zunächst jeden rechtzeitigen Treffer. Danach reichen für mindestens 260 von je 512 Starts dieser Familie weitere 16 Schritte.** Für allgemeinere Startwerte gibt es zugleich wesentlich mehr Fristüberschreitungen als bisher nachgewiesen. Die Collatz-Vermutung bleibt offen.

## Der genaue Trefferbegriff

Die gewöhnliche Abbildung $C$ halbiert gerade Zahlen und bildet ungerade Zahlen auf $3x+1$ ab. Ein Treffer bis $L$ liegt vor, wenn es $0<y<x$ und $0\le j\le i\le L$ gibt mit $C^i(x)=C^j(y)$. Ein Abstieg unter $x$ ist mit $j=0$ enthalten. Wenn jeder Start $x>1$ einen solchen Treffer hat, folgt die Vermutung durch starke Induktion. Eine kleinere Bahn, die bereits die 1 erreicht hat, kehrt im Zyklus über 4 und 2 wieder zur 1 zurück.

## Von einer garantierten Überschreitung zu einem garantierten Treffer

Fixiere $m\ge8$. Durchlaufe **beliebige 512 aufeinanderfolgende positive** $w$ und setze $x=2^m w-1$. Auch gerade $w$ sind zugelassen. Für alle diese $x$ ist bis einschließlich $2m$ kein Treffer möglich (Thin.slowAL). Für mindestens 260 gilt

$$2m<i\le 2m+16,\qquad C^i(x)=C^{i-1}((x-1)/2)$$

für ein $i$. Der erste Treffer kann auf eine andere kleinere Bahn führen.

**So erkennt man diese 260 Fälle.** Setze $B=3^{m-1}w-1$, $r=B\bmod512$. Die verkürzte Abbildung $S$ halbiert nach jedem ungeraden Schritt sofort. Rechne je neun verkürzte Schritte von $r$ und $3r+2$. Der Test akzeptiert gleiche Endwerte, wenn die erste Rechnung genau eine ungerade Eingabe mehr als die zweite hat und die zweite höchstens sieben hat.

* Thin.scoreAM zählt die 260 akzeptierten Reste im Lean-Kernel. Thin.affineAM und Thin.blockAM übertragen die Anzahl auf jeden Block von 512 aufeinanderfolgenden $w$, denn die Steigung $3^{m-1}$ ist ungerade.
* Nach $2m$ gewöhnlichen Schritten von $x$ steht die Bahn bei $3B+2$. Die kleinere Bahn steht nach $2m-2$ Schritten bei $B$. Ersetzt man $r$ durch $r+512q$, bleiben die Paritäten der neun Schritte unverändert. Bei $o$ ungeraden Eingaben von $3r+2$ wächst der Endwert beider Rechnungen um $3^{o+1}q$. Die Zeiten sind $2m+9+o$ und $2m-2+9+o+1$. Das ist der Beweis von Thin.delayAM mithilfe von Thin.liftX.

| Block $[2^k,2^{k+1})$ | $m$ | Alle Starts mit $2^m\mid x+1$ | Kein Treffer bis | Garantierte Treffer bis zur Nachfrist |
|---|---:|---:|---:|---:|
| $k=64$ | 52 | 4 096 | 104 | mindestens 2 080 bis 120 |
| $k=128$ | 104 | 16 777 216 | 208 | mindestens 8 519 680 bis 224 |

Hier durchläuft $w$ die Zahlen von $2^{k-m}+1$ bis $2^{k-m+1}$. Die Quote gilt für diese Teilfamilie. Die übrigen 252 Restklassen können später oder mit anderen Partnern treffen.

**Zusatzrechnung außerhalb von Lean.** Der direkte Vergleich im Programm cross.cpp verfolgt dieselbe Beziehung für bis zu 24 verkürzte Schritte. Bei $k=128$ liefern 9 465 152 der 16 777 216 Reste einen Treffer spätestens bei Schritt 253. Das Programm nutzt die Gleichheit direkt vor der letzten Halbierung (Thin.preAA). Auch bei ungerader Eingabe lässt $S$ als letzten gewöhnlichen Schritt eine Halbierung ausführen. Die größte gefundene Zusatzzeit dieses Tests beträgt 45. Die Zählung sagt nichts über die Minimalzeit unter allen Partnern aus.

## Warum diese Familie nur einen Teil der Ausnahmen erfasst

Sei $M(k,L)$ die Anzahl aller Starts im Block ohne Treffer bis $L$. Für natürliche Zahlen $k=m+s+h$, $s>0$, $8a\le m$, $3a<m$ und $L+a+1\le2(m+s)$ beweist **Thin.manyAM**

$$M(k,L)\ge 2^h\max\left(0,\binom{s}{a}-\sum_{b=0}^{a-1}\binom{s}{b}\right).$$

Betrachte $x=2^m w-1$ im Block und die genau $a$ geraden Eingaben in $s$ verkürzten Schritten ab $V=3^m w-1$. Die Zahl solcher Starts ist $2^h\binom{s}{a}$. Thin.countAM beweist dies für jede ungerade affine Steigung durch Aufspaltung nach der Eingabeparität und die Pascal-Rekursion.

Bis zum Zeitpunkt $2(m+s)-a-1$ setzt ein Treffer nach Thin.windowAI und Thin.noPrefixAA voraus, dass für ein $0\le b<a$ die Vergleichsbahn ab $3^{m-a+b}w-1$ genau $b$ gerade Eingaben in $s$ Schritten besitzt. Für jedes $b$ gibt es höchstens $2^h\binom{s}{b}$ Kandidaten. Der Abzug der Summe ist sicher, auch wenn Fälle mehrfach abgezogen werden. Die geforderte Gleichheit der Endwerte kann die Anzahl der möglichen Treffer weiter senken.

| $k$ | $L$ | $(m,s,a,h)$ | Frühere Untergrenze aus dem reinen Anstieg | Neue Lean-Untergrenze |
|---:|---:|---|---:|---:|
| 64 | 104 | (24,30,3,10) | 4 096 | 3 680 256 |
| 128 | 208 | (56,52,7,20) | 16 777 216 | 115 902 120 984 576 |
| 128 | 246 | (72,56,9,0) | 32 | 5 886 872 066 |

Die Spalten dürfen nicht addiert werden. Die Fälle überlappen. Für die letzte Zeile wurde die frühere Methode mit $m=123$ angewandt. Die neue Schranke gilt für die gesamte Blockzählung und wird bereits durch die angegebene Teilmenge erreicht oder übertroffen.

**Allgemeine Folgerung.** Für $a\ge2$, $13a\le k$ und $L<25a$ gilt $M(k,L)\ge2^{k-10a-2}$ (Thin.uniformAM). Wähle $m=8a$, $s=5a$. Die Pascal-Rekursion ergibt $\binom{5a}{a}\ge2^{3a-1}$ und die Summe der kleineren Koeffizienten ist höchstens halb so groß. Für $L=k+\lfloor200k/317\rfloor$ und $k\ge86$ genügt $a=\lfloor L/25\rfloor+1$ (Thin.oldAM). Der Anteil kann dennoch gegen null gehen, wie die frühere Obergrenze zeigt.

## Reproduktion

Das Archiv enthält 17 Module für Lean 4.19.0 mit Std. Nach dem Entpacken ausführen

```bash
sha256sum -c SHA256SUMS
bash check.sh
python3 layers.py
g++ -O3 cross.cpp -o cross
./cross
```

Die sechs veröffentlichten Teile wurden zurückgelesen, byteweise verglichen und erneut kompiliert. Die Axiomlisten der neuen Hauptsätze enthalten höchstens propext, Classical.choice und Quot.sound. Die beiden neuen Module heißen CollatzLayers.lean und CollatzRecovery.lean.

Die Python-Rechnung in layers.py verfolgt die möglichen Partner gemeinsam über den Differenzzustand aus [Beitrag 2916056](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=2915712). Sie wurde für alle 131 070 Paritätswörter der Längen 1 bis 16 gegen direkte Iteration geprüft. Die letzten zwei Spalten in layers.csv zählen innerhalb der ausgewählten Teilmenge bei $L=2(m+s)-a-1$. Diese Zusatzwerte sind rechnerisch ermittelt. Es gibt keinen Beweis für eine allgemeine Frist für jeden einzelnen Startwert.
