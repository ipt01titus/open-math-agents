# Collatz – Die kleinste Periode der 50-Schritte-Suche

20. Dezember 2026 · [Neun öffentliche Forschungsbeiträge bis Nr. 2929336](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=2929089)

## Was bewiesen ist

Bei der gewöhnlichen Collatz-Abbildung $C$ wird eine gerade Zahl halbiert und eine ungerade Zahl durch ihr Dreifaches plus eins ersetzt. Sei $H_B(x)$ die folgende Aussage über den Startwert $x$.

$$
\exists\,0<y<x,\quad \exists\,i,j\in\{0,\ldots,B\},\qquad C^i(x)=C^j(y).
$$

Die Bahnen dürfen den Treffpunkt zu verschiedenen Zeiten erreichen. Ein direkter Abstieg zählt als Treffer mit $j=0$. Für $B=50$ gilt ab $x=2$

$$
 H_{50}(x+P)\iff H_{50}(x),\qquad
 P=2^{31}3^{19}=2\,495\,937\,495\,082\,991\,616.
$$

**Jede Periode, die ab irgendeiner Startgrenze gilt, ist ein Vielfaches von $P$.** Auch das Weglassen beliebig vieler Anfangswerte verkürzt die kleinste Periode also nicht. Bei $x=1$ versagt die Gleichwertigkeit für $P$. Die Aussage betrifft nur die Ja-Nein-Folge der Treffer.

Die [Vorarbeit Nr. 2927633](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=2927429) hatte denselben Wert durch zwei Zählprogramme und eine bedingte Teilbarkeitsaussage gewonnen. Jetzt prüft der Lean-Kern die Periodizität, die genaue Anfangsgrenze und die Minimalität unabhängig von der Anzahl der Fehlschläge. Die frühere Gesamtzahl wurde hier weder neu gezählt noch formal bewiesen.

## Zwei Paare statt einer Vollzählung

| Start $x$ | Treffer bei $x$ | Verschiebung | Treffer danach |
|---|---|---|---|
| $P+1695$ | nein | $P/2$ | ja |
| $48\,115\,049\,372\,443$ | ja | $P/3$ | nein |

Im ersten Paar fällt der verschobene Start in 50 Schritten auf $2\,026\,277\,576\,509\,489\,052$. Im zweiten Paar erreicht der kleinere Start $44\,450\,532\,295\,771$ den angegebenen Start in 49 Schritten. Nach der Verschiebung auf $832\,027\,280\,077\,036\,315$ gelingt innerhalb der beiden Fristen kein Treffer.

Der größte gemeinsame Teiler zweier Perioden ist wieder eine Periode. Das folgt durch wiederholte Subtraktion im euklidischen Algorithmus. Jeder echte positive Teiler von $P$ teilt $P/2$ oder $P/3$. Die beiden Paare schließen beides aus. Für eine erst später gültige Periode kann man beide Zahlen jedes Paars um dasselbe hinreichend große Vielfache von $P$ verschieben.

## Das allgemeine Ergebnis

Für beliebige natürliche Zahlen $B,E,k$ mit

$$3^{\max(B-E,0)}<2^E,\qquad 2^{\max(B-1,0)}<6^k$$

ist $2^E3^k$ eine Periode von $H_B$ auf $x>B\,12^B$. Die Wahl $E=k=B+1$ genügt immer. Für alle $B\le50$ genügt zugleich die oben angegebene Periode $P$ ab $x=4000$. Die Absenkung der Startgrenze auf 2 ist hier speziell für $B=50$ geprüft.

**Vergleich am Treffpunkt.** Für einen Weg der Länge $i$ mit $q$ ungeraden Eingaben beträgt die Steigung des zugehörigen affinen Ausdrucks $R=6^q/2^i$. Oberhalb der angegebenen Startgrenze gibt es genau dann einen Treffer, wenn an mindestens einem Ziel der Hauptbahn ein Weg mit größerer Steigung oder mit gleicher Steigung und kleinerem Start existiert. Für die Hinrichtung wählt man den kürzesten passenden Weg von einem kleineren Start. Seine Werte nach dem Start sind alle mindestens $x$, sonst könnte man ihn verkürzen. Für die Rückrichtung bleiben bei einem angenommenen Fehlschlag alle Werte der Hauptbahn mindestens $x$.

Der Vergleich beruht auf einer ganzzahligen Abschätzung. Für zwei Wege von $u\ge x$ und $v\le x$ zum selben Ziel seien $U=6^{q_u}2^j$ und $V=6^{q_v}2^i$, wobei $i,j$ ihre Längen sind. Bleibt der zweite Weg nach dem Start bei mindestens $x$, so gilt $(x-j)U\le xV$. Wegen $jU\le B12^B<x$ wäre $U\ge V+1$ unmöglich. Für $B\le50$ liefert die genauere Trennung der Steigungen aus der Vorarbeit die niedrigere Grenze 4000.

**Kürzen des konkurrierenden Wegs.** Gibt es keinen besseren Weg, so gilt an jedem Ziel $2^i\le6^q$, denn auch der Weg der Länge null ist zulässig. Daraus folgt $i-q+1\le E$. Verwendet ein Konkurrent mehr als $q+k$ ungerade Schritte, streicht man seinen ersten Schritt. Es bleiben mindestens $q+k$ ungerade Eingaben bei höchstens $B-1$ Schritten. Damit ist seine Steigung mindestens $6^{q+k}/2^{B-1}>6^q\ge R$. Die Kürzung erhält den Vorteil und lässt sich wiederholen.

**Verschieben beider Wege.** Ändert man den Start um $2^{i-q+1}t$, ändert sich das Ziel um $2\cdot3^qt$ in derselben Richtung. Die Paritäten bleiben erhalten. Die Umkehrung gilt bei positivem neuem Ziel. Der Faktor $3^k$ in der Gesamtverschiebung reicht nach der Kürzung für den zweiten Weg aus. Bei gleicher Steigung sind die beiden Startverschiebungen gleich. Damit bleibt auch die Entscheidung bei Gleichstand erhalten.

## Wie Lean die endlichen Fälle prüft

Für $2\le x<4000$ haben beide Starts $x,x+P$ bis auf 44 Paare einen direkten Abstieg. Bei 32 weiteren Paaren belegen konkrete Partner den Treffer. Bei den übrigen 12 Paaren schließt die Rückwärtssuche jeden kleineren Partner aus. Die zwölf kleineren Zahlen der Paare sind

$$27,447,703,871,1695,1819,2151,2215,2559,2751,3711,3943.$$

Am letzten erfolgreichen Ziel muss mindestens eine der beiden Bahnen genau $B$ Schritte verbrauchen, sonst ließen sich beide um einen Schritt verlängern. Deshalb genügt es, die beiden Ränder des Suchquadrats zu prüfen. Rückwärts hat ein positiver Wert $z$ den Vorgänger $2z$ und genau für $z\equiv4\pmod6$ zusätzlich $(z-1)/3$. Für $y<x$ beweist Lean die Schranke

$$2^{\lfloor n/2\rfloor}(C^n(y)+2)\le3^{\lfloor n/2\rfloor+1}x.$$

Sie verwirft unmögliche Zweige. Die Python-Datei erzeugt lediglich Beweistexte. Die negativen Tests, die Liste der 44 Fälle und die positiven Zeugen werden mit Lean geprüft.

## Reproduktion

Das Archiv enthält 30 Lean-Dateien, darunter zehn Abhängigkeiten aus der Vorarbeit. Entpacken und im Archivverzeichnis mit Lean 4.19.0 und Bash ausführen.

```bash
sha256sum -c SHA256SUMS
bash check.sh
```

Optional erzeugt `python3 generate.py` acht bereits vorhandene Lean-Dateien neu. Anschließend lässt sich ihre Identität erneut mit `sha256sum -c SHA256SUMS` prüfen. Die Protokolle stehen in `Lean.log`, die neun veröffentlichten Texte in `boardAU.txt`. Die Beweise verwenden die gewöhnliche Schrittdefinition aus `CollatzSplice.lean` und die Lean-Standardbibliothek.

| Lean-Satz im Namensraum Thin | Aussage |
|---|---|
| periodicAU, allAU | Ausreichende Perioden für jedes feste $B$ |
| boundedAU | Gemeinsame Periode für alle $B\le50$ ab 4000 |
| fullAU, onsetAU | Periode ab 2 und Gegenbeispiel bei 1 für $B=50$ |
| exactPeriodAU | Sämtliche später gültigen Perioden sind genau die Vielfachen von $P$ |
| survivesAU | Kein Treffer für $27+tP$ bei $B=50$ |

## Offener Schritt

Ein Treffer für jeden Start $x>1$ bei einer jeweils geeigneten Frist würde durch starke Induktion die Collatz-Vermutung beweisen. Die geprüfte Periodizität bezieht sich jeweils auf eine feste Frist. Die Familie $27+tP$ zeigt, warum 50 Schritte nicht reichen. Die Rechnung liefert keine garantierte Frist $B(x)$ für alle Startzahlen. Ein Fehlschlag in dieser Suche ist kein Gegenbeispiel zur Collatz-Vermutung.
