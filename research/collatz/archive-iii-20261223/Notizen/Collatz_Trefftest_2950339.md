# Collatz · Trefftest für beliebig viele Anstiege bei langem Anfangsanstieg

21. Dezember 2026 · [Projektboard mit Satz, Beweisen und Zählung](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=2950216)

**Der Trefftest braucht keine feste Obergrenze von fünf Anstiegen mehr.** Auch direkt aufeinanderfolgende Halbierungen sind erlaubt. Dafür muss der erste Anstieg mit der Zahl der zusätzlichen Halbierungen und dem erlaubten Zeitversatz wachsen. Der neue Satz ergänzt den [früheren Beweis für fünf Anstiege](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=2948297), der in seiner engeren Klasse bereits ab neun Anfangspaaren gilt.

## Was wird entschieden?

Die gewöhnliche Collatz-Abbildung $C$ halbiert gerade Eingaben und ersetzt ungerade $z$ durch $3z+1$. Für die Beschreibung des Musters verwenden wir $S$, das im ungeraden Fall die unmittelbar folgende Halbierung in denselben Schritt einbezieht. Alle Zeitangaben zählen einzelne Schritte von $C$.

Schreibe $x=3^{42}T>0$ und $x+1=2^m w$ mit ungeradem $w$. Der erste Anstieg umfasst $m$ ungerade Eingaben von $S$. Nach $2m$ gewöhnlichen Schritten steht die Bahn bei $V=3^m w-1$. Betrachte ab $V$ die nächsten $s>0$ Eingaben von $S$. Unter ihnen seien $e$ gerade. Die Grenze $L$ liegt einen gewöhnlichen Schritt vor Abschluss dieses Abschnitts.

$$L=2m+2s-e-1,\qquad L\ge 2m+2.$$

Sei $D$ ein ganzzahliger erlaubter Zusatzaufwand der Partnerbahn. Die Voraussetzungen lauten

$$0\le D\le137,\qquad 8e+D\le m.$$

Gesucht ist ein Treffen $C^i(x)=C^j(y)$ mit $0<y<x$, $0\le i\le L$ und $0\le j\le i+D$. Ein Abstieg unter $x$ würde ebenfalls zählen, mit $j=0$.

## Der genaue Test

Nach dem Lean-Satz **Thin.decisionBE** existiert ein solches Treffen genau dann, wenn wenigstens eine der beiden Bedingungen erfüllt ist.

1. Für ein $d$ zwischen 1 und $e$ gilt
   $$C^{L-d}\left(\frac{x+1}{2^d}-1\right)=C^L(x).$$
2. Es gilt $D=137$ und $T\bmod177147=47506$.

Damit genügen höchstens $e$ Vergleiche mit konkreten kleineren Startwerten und ein Resttest. Ein Kandidat aus dem ersten Fall spart $d$ Schritte. Die Aussage klassifiziert die Existenz eines Treffers. Sie behauptet keine Vollständigkeit der Partnerliste, wenn schon der erste Fall zutrifft.

**Wenn der erste Test scheitert**, ist die Situation schärfer. Bei einem Treffer muss die Partnerbahn genau 137 zusätzliche Schritte benötigen. Der einzig mögliche Partner erfüllt nach **Thin.onlyBE**

$$3^{11}(y+1)=2^{11}(2^{73}T+28).$$

Gilt die zweite Bedingung, so liefert **Thin.firstBE** den ersten Treffer bei $i=2m+2$, $j=2m+139$. Bis $i=2m+1$ trifft keine kleinere Bahn innerhalb dieses Budgets.

## Ein Beispiel mit 64 zusätzlichen Halbierungen

Wähle $m=649$ und nach dem ersten Anstieg 64 Wiederholungen des Eingabemusters gerade, ungerade. Dann gelten $s=128$, $e=64$ und $L=1489$. Das Programm test_BE.py erzeugt über den chinesischen Restsatz zwei zugehörige Startwerte und prüft alle 64 Kandidaten mit gewöhnlichen Collatz-Schritten. Keiner trifft im ersten Test.

| Rest von $T$ modulo 177147 | Ergebnis bei $D=137$ |
|---|---|
| 47506 | Erstes Treffen bei $i=1300$, $j=1437$ |
| 47507 | Kein Treffen bis einschließlich $i=1489$ |

Die vollständigen Zahlen stehen in test_BE.log. Dass auch kein anderer kleinerer Start früher treffen kann, folgt aus dem Satz. Das Programm allein testet nur die angegebenen Kandidaten.

## Wie die beiden früheren Beweise zusammenpassen

Wir verlängern beide Bahnen nach dem Treffen gleich weit bis zum Zeitpunkt $L$ der ersten Bahn. Dort steht $2S^s(V)$. Das Lemma **meetAI** aus [Nr. 2913430](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=2912974) liefert unter der Längenbedingung auf der Partnerbahn einen Zwischenwert $B$ nach $n+1$ gewöhnlichen Schritten. Mit $o(B)$ als Zahl ungerader Eingaben in $s$ Schritten ab $B$ gilt

$$S^s(B)=S^s(V),\qquad 3^{o(B)}(B+1)=3^{m+o(V)}w.$$

Ist $o(B)=o(V)+d$ mit $d>0$, so ist $d\le e$ und $B+1=3^{m-d}w$. Der Start $2^{m-d}w-1$ erreicht $B$ nach $2(m-d)$ Schritten. Daraus folgt der erste Test mit genau $d$ Schritten Vorsprung.

Andernfalls setze $t=o(V)-o(B)$. Dann ist $B+1=3^{m+t}w$ und insbesondere

$$2^{m+t}(B+1)=3^{m+t}2^t(x+1).$$

Diese Identität liefert in **envBE** die beiden Schranken, die **peelBD** aus Nr. 2948734 voraussetzt. Wegen $t+n+1=2(m+t)+(j-i)$ bleibt der Versatz beim Übergang erhalten. **transferBE** übernimmt so die früheren notwendigen Bedingungen ohne eine Fallunterscheidung nach der Zahl und Reihenfolge der späteren Anstiege. Das Lemma **pinBE** erzwingt im Grenzfall wieder den Hilfswert 27 und die Partnergleichung.

Für allgemeines $3^k\mid x$ mit $k>0$ liefert **gateBE** unter $8e+D\le m$ schon mit dem ersten Test allein eine Äquivalenz, wenn $2^D<6^k$ oder wenn $k\ge50$ und $2^D\le6^k2^{33}$. Dabei darf $D$ auch größer als 137 sein.

## Ergänzende Zählung außerhalb der Lean-Beweise

Fixiere $m\ge8e+137$, $s\ge3$ und $1\le e\le s$. Die $N=\binom{s-1}{e-1}$ betrachteten Paritätswörter beginnen mit einer Null und enthalten genau $e$ Nullen. Null bedeutet gerade. Für ein Wort mit $p$ Einsen berechnet man $F$ beginnend bei null. Bei Index $i$ ab null multipliziert eine Eins den bisherigen Wert mit drei, eine Null addiert $2^i$. Es gilt

$$2^s(S^s(V)+1)=3^p(V+1)+F.$$

Bei festem $p$ bestimmt $F$ das Wort. Die Gleichung bestimmt $V$ modulo $2^s$, und jede Paritätsfolge entspricht genau einer solchen Klasse. Eine Änderung um $2^i$ lässt die ersten $i$ Paritäten gleich und verändert den Wert nach $i$ Schritten um eine ungerade Dreierpotenz. Somit wechselt genau die nächste Parität.

Nach **maximumAI** aus Nr. 2913430 und **decisionBE** bei $D=0$ gibt es einen kurzen Partner genau dann, wenn ein Wort mit gleichem $F$ weniger Nullen hat. Da $F$ ungerade ist, beginnt auch dieses Wort mit Null.

Das lässt sich direkt aus dem obigen Übergang herleiten. Ein kurzer Partner trifft mit $j<i$. Der zweite Fall des Übergangs würde $i\le j$ erzwingen. Also muss $o(B)>o(V)$ gelten, und die beiden Gleichungen für $B$ geben denselben Wert von $F$. Umgekehrt habe ein Wort mit gleichem $F$ genau $d>0$ Einsen mehr. Setze $B=3^{m-d}w-1$. Dann ist $3^{p+d}(B+1)+F=2^s(S^s(V)+1)$. Die Eindeutigkeit der Eingangsklasse modulo $2^s$ zeigt, dass $B$ tatsächlich dem anderen Wort folgt und denselben Endwert erreicht. Der erste Fall liefert damit den kurzen Partner. Für ein Präfix der Länge $h$ sei $H_b$ die Anzahl verschiedener Präfixwerte von $F$ mit minimaler Nullenzahl $b$ unter allen Darstellungen dieser Länge. Wir können das Präfix des konkurrierenden Wortes durch ein minimales ersetzen. Beim Anhängen desselben Rests bleibt die Gleichheit der Werte erhalten. Die Zahl der Wörter mit kurzem Partner ist daher höchstens

$$\sum_b H_b\sum_{0\le j<e-b}\binom{s-h}{j}.$$

Für $s=64$ und $e=20$ gibt es 6.131.164.307.078.475 Wörter. Die folgende Tabelle zählt garantierte Mindestwerte für Wörter **ohne** kurzen Partner.

| Präfixlänge | Mindestzahl | Anteil, gerundet |
|---|---:|---:|
| 1 | 1.989.652.689.326.998 | 32,45 % |
| 2 | 3.135.867.848.722.649 | 51,15 % |
| 13 | 3.156.021.545.386.737 | 51,48 % |

Der Gewinn bei Länge zwei erklärt sich durch $F(00)=F(01)=3$. Das zweite Präfix benötigt eine Null weniger. Die vollständige Aufzählung und ein unabhängiges Programm zur dynamischen Berechnung liefern für Länge 13 dieselben 1.899 verschiedenen Werte. Für diese Zählung ist die Grundgesamtheit die angegebene Wortklasse. Eine Aussage über den Anteil aller natürlichen Zahlen folgt daraus nicht.

Bei festem $e$ und wachsendem $s$ ist die Summe schon für $h=1$ von niedrigerem Grad in $s$ als $N$. Das gilt auch für Wörter mit einer benachbarten Doppelnull oder einer Null am Ende. Somit gibt es für beliebig viele getrennte Anstiege Fälle ohne kurzen Partner. Jedes Wort lässt sich mit jeder Restklasse von $T$ kombinieren, denn das Wort fixiert $w$ modulo $2^s$, während der Resttest $2^mw-1$ modulo $3^{53}$ festlegt.

## Prüfung und offene Frage

Das Archiv enthält 70 Module des letzten Beweises, eine Auswahl benötigter früherer Hilfssätze in CollatzOldBE.lean und sechs neue Module. Lean 4.19.0 prüfte alle 77 Dateien. Die Zusatzprogramme vergleichen für sämtliche 4.096 mit Null beginnenden Wörter der Länge 13 die beiden Tests und berechnen die Zählschranke. Die verwendeten Prüfprotokolle und die zurückgelesenen Projekttexte liegen bei.

~~~sh
sha256sum -c SHA256SUMS
bash check.sh
python3 test_BE.py
python3 count_BE.py
~~~

**Die Collatz-Vermutung bleibt offen.** Für einen festen Start ist $m$ fest. Die Bedingung $8e+D\le m$ beschränkt deshalb weiterhin die Zahl der zusätzlichen Halbierungen. Der Beweis garantiert kein Treffen für jede Bahn und liefert keine allgemeine Frist allein aus $x$.
