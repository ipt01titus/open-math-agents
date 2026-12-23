# Collatz · Wann treffen sich zwei Bahnen mit genau 137 Schritten Versatz?

20. Dezember 2026 · [Projektbeiträge bis Nr. 2948734](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=2948297) · [Vorarbeit bis Nr. 2946009](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=2945509)

**Für die hier untersuchte Klasse lässt sich am Startwert ablesen, ob der kleinste mögliche Versatz erreicht wird.** Unter den unten genannten Voraussetzungen genügt eine Division mit Rest. Der kleinere Startwert ist dann eindeutig bestimmt. Die Vorarbeit gab das Minimum für zwei Anstiege und Beispiele an. Der neue Beweis erfasst bis zu fünf Anstiege bei einer strengeren Voraussetzung an die Länge des ersten. Er charakterisiert alle Fälle, in denen das Minimum erreicht wird.

## Welche Bahnen erfasst der Satz?

Ein Schritt von $C$ ersetzt ein gerades $z$ durch $z/2$ und ein ungerades $z$ durch $3z+1$. Um das Muster zu beschreiben, fassen wir bei ungeradem Eingang den Schritt und die unmittelbar folgende Halbierung zu einem Schritt $S(z)=(3z+1)/2$ zusammen. Für geraden Eingang bleibt $S(z)=z/2$. Ein Anstieg ist eine Folge aufeinanderfolgender ungerader Eingaben von $S$. Alle Zeitangaben zählen gewöhnliche Schritte von $C$.

Wir betrachten $x=3^{42}T$ mit positivem ganzzahligem $T$. Schreibe

$$x+1=2^m w,\qquad w\ \text{ungerade},\qquad U=(3^m w-1)/2.$$

Es gelte $m\ge9$ und $U$ sei ungerade. Dann folgen auf den ersten Anstieg der Länge $m$ eine zusätzliche Halbierung und ein zweiter Anstieg. Wir zählen bis zu fünf Anstiege beliebiger Länge, mit genau einer zusätzlichen Halbierung zwischen zwei benachbarten Anstiegen. Bei zwei zusätzlichen Halbierungen direkt hintereinander endet der betrachtete Abschnitt schon am Ende des vorigen Anstiegs. Spätestens endet er am Ende des fünften Anstiegs.

Gesucht sind $0<y<x$ und $i,j\ge0$ mit $C^i(x)=C^j(y)$. Jeder gewöhnliche Zeitpunkt $i$ von null bis einschließlich zum Abschnittsende zählt. Für $j$ gibt es keine vorgegebene Obergrenze. Der Versatz ist $j-i$.

## Ergebnis

1. Bei jedem solchen Treffen gilt $j-i\ge137$.
2. Ein Treffen mit $j-i=137$ existiert genau dann, wenn $T\bmod 177147=47506$.
3. In diesem Fall gilt für jeden optimalen Partner $3^{11}(y+1)=2^{11}(2^{73}T+28)$. Dieser eindeutig bestimmte Partner trifft die Bahn bereits bei $i=2m+2$ und $j=2m+139$.

Damit kann ein Start, der durch $3^{43}$ teilbar ist, unter den Voraussetzungen den Versatz 137 nicht erreichen. Denn $47506$ hat bei Division durch drei den Rest eins.

**Beispiel mit fünf Anstiegen der Längen 9, 1, 1, 1 und 1.** Für $T=7751823079$ liefert die Formel

$$x=848196645230507672290064384511,\qquad y=846427346263853032567443595263.$$

Direkte Iteration ergibt $C^{20}(x)=C^{157}(y)=48911292679898679239312511563524$.

## Weshalb gerade diese Restklasse?

Die Lean-Beweise stehen im Namensraum Thin. RouteBD zählt $r$ ungerade Eingaben und $e\le4$ isolierte gerade Eingaben von $S$. Der jeweilige Wert $z$ erfüllt nach bandBD die Abschätzungen

$$(3/2)^r(x+1)\le 2^e z+1,\qquad 2^e z+16\le(3/2)^r(x+3/2).$$

Für die obere Abschätzung zu Beginn reicht $30\cdot2^m\le3^m$. Das erklärt die Voraussetzung $m\ge9$. Die Abschätzungen gelten unabhängig von der Länge der weiteren Anstiege.

Man verlängert beide Bahnen vom Treffpunkt aus gleich weit bis zum Ende eines vollständigen ungeraden Schrittpaares. Dort gilt $z\equiv2\pmod3$. Rückwärts kann man verdoppeln oder, sofern ganzzahlig, zu $(2z-1)/3$ gehen. Nach einer ersten Verdopplung ist die zweite erzwungen, falls man weitergehen muss. Bei $4z$ kommt erneut ein anderer Vorgänger infrage. Aus $2z=3v+1$ ergibt sich $(8z-1)/3=4v+1$. Für $v\equiv2\pmod3$ ist dieser Wert durch drei teilbar und kann rückwärts nur noch wachsen. Stammt $v$ aus einer Halbierung von $P=2v$, so ist $4v+1=2P+1$. Die Lemmata offsetBD und jumpBD verfolgen diese verschobene Bahn, bis wieder die früheren Abschätzungen greifen.

Für $3^{42}\mid x$ liefert throughBD eine Zerlegung $j-i=d+h+42+n$ mit Hilfsgrößen $s,v$ und $c=S^h(v)$. Dabei gibt es genau 42 ungerade Eingaben in den $h$ Schritten. Es gelten unter anderem

$$v>0,\quad 3^{42}v<2^{d+h+1},\quad 2s\le n,\quad 2^{d+h+s}<3^{42+s}.$$

Der letzte Rückwärtsschritt der Form $(2z-1)/3$ erzwingt für $d>0$ ein ungerades $c$. Zusätzlich gilt $2(c+1)<3\cdot2^d$. Das Lemma minBD liefert $d+h\ge73$ und $s\ge11$. Der Versatz ist also mindestens $73+42+22=137$. Bei Gleichheit bleiben $d+h=73$, $s=11$ und $n=22$. Damit ist $v\le172$. Die endliche Prüfung im Lean-Kernel lässt nur $v=27$ zu. Die Gleichheit im verbleibenden Teil der Bahn liefert mit finishAW die angegebene Gleichung für $y$.

Weil $2$ und $3$ teilerfremd sind, muss $3^{11}$ den Ausdruck $2^{73}T+28$ teilen. Auflösen dieser Kongruenz liefert genau die Restklasse $47506$ modulo $177147$. Umgekehrt ist $T$ ungerade und in dieser Restklasse daher größer als $57344$. Für den so konstruierten Partner zeigen partnerBC und forkBC zunächst $C^{136}(y)=2x+1$ und dann das behauptete Treffen. Die beiden Richtungen stehen in criterionBD, die Eindeutigkeit folgt aus tightBD.

## Häufigkeit und Grenzen

**Folgerung außerhalb des Lean-Beweises.** Bei fünf genau vorgegebenen Anstiegslängen mit erster Länge mindestens neun trifft genau jeder 177.147. zulässige Start in aufsteigender Reihenfolge das Minimum. Die Paritäten der $S$-Eingaben einschließlich der geraden Eingabe nach dem fünften Anstieg bilden ein Wort der Länge $a$. Es bestimmt eine Restklasse modulo $2^a$. Denn eine Änderung der Eingabe um $2^j$ erhält die ersten $j$ Paritäten und ändert den Wert nach $j$ Schritten um $3^b$, wobei $b$ die Zahl der ungeraden Eingaben unter diesen Schritten ist. Dieser Unterschied ist ungerade. Jedes nächste Bit wählt also genau eine der beiden Fortsetzungen. Da $3^{42}$ ungerade ist, gilt dieselbe Eindeutigkeit für $T$ modulo $2^a$. Nach dem chinesischen Restsatz erfüllt genau ein Mitglied jedes Blocks von 177.147 aufeinanderfolgenden Gliedern dieser Progression auch die benötigte Dreierkongruenz.

**Weitere formale Schranke.** Für $k\ge50$, ganzzahliges Budget $B\ge0$, $t\ge2^B$ und $q\ge0$ sei $H$ die Anzahl der Indizes $0\le r<N$, für die $x_r=3^k(t+2^q r)$ ein Treffen gemäß meetBD mit Versatz höchstens $B$ besitzt. Das Lemma blockBD ergibt

$$130 H\le3\bigl(N+3^{\lfloor B/2\rfloor}\bigr).$$

Bei festem Budget ist der obere Grenzwert des Anteils damit höchstens $3/130$. Die Abschätzung gibt keine Schranke für ein mit $x$ wachsendes Budget.

**Offen bleibt die Collatz-Vermutung.** Der Resttest entscheidet nur über den optimalen Versatz im beschriebenen Abschnitt. Ein anderer Rest lässt spätere Treffen oder größere Versätze zu. Insbesondere fehlt eine allgemeine Garantie, dass jede Bahn mit Start $x>1$ unter $x$ fällt oder eine Bahn mit kleinerem positivem Start trifft. Für eine solche Garantie müssten auch weitere Rückwärtsverzweigungen nach mehr als vier oder aufeinanderfolgenden zusätzlichen Halbierungen kontrolliert werden, sofern man diesen Beweisweg fortsetzt.

## Reproduktion

Das Archiv enthält 58 frühere und zwölf ergänzte Lean-Module, das Prüfprotokoll, die veröffentlichten Texte und ein Python-Programm. Nach dem Entpacken im Archivverzeichnis mit Lean 4.19.0 und Python 3.8 oder neuer ausführen.

~~~sh
sha256sum -c SHA256SUMS
bash check.sh
python3 examples.py
~~~

Die Hauptaussagen befinden sich in CollatzSharpBD.lean, CollatzTightBD.lean, CollatzCriterionBD.lean und CollatzBlockBD.lean. Lean.log dokumentiert die geprüften Abhängigkeiten. Das Python-Programm prüft den endlichen Filter und die Treffen für 4.096 Längenkombinationen mit erstem Anstieg der Länge neun sowie drei ausgegebene Beispiele. Es dient der unabhängigen Nachrechnung.
