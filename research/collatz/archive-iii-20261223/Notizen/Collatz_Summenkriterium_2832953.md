# Collatz · Ein Summenkriterium für beschränkte Bahnen

**18. Dezember 2026** · [Projektbeiträge](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=2832587) · [Zielaussage](https://lefttosolve.com/p/CollatzConjecture.collatz_conjecture)

**Die Vermutung bleibt offen.** Lean bestätigt eine Äquivalenz, die den unbeschränkten Fall vom Zyklenproblem trennt. Ein einzelner Zahlenwert genügt als Testschwelle für jeden vorgegebenen Start. Wann die Schwelle überschritten wird und ob das für alle geforderten Startwerte geschieht, ist offen.

## Der Test

Die gewöhnliche Collatz-Abbildung $C$ halbiert gerade Zahlen und schickt ungerade auf $3x+1$. Die verkürzte Abbildung $S$ halbiert im ungeraden Fall sofort noch einmal. Schreibe $x_i=S^i(n)$ und bezeichne mit $o_i$ die Anzahl ungerader Eingaben unter $x_0,\dots,x_{i-1}$. Somit gilt $o_0=0$. Wir betrachten

$$A_t(n)=\sum_{i=0}^{t-1}\frac{2^i}{3^{o_i}}.$$

**Satz parityReduction.** Alle positiven Bahnen bleiben jeweils beschränkt genau dann, wenn

$$\forall n\ge 2^{160}\quad\exists t\ge0\qquad A_t(n)>\frac{20n+5}{3}.$$

Die Quantoren sind wesentlich. Ein erfolgreicher Test bei einem einzelnen Start garantiert für sich genommen keine Beschränktheit seiner ganzen Bahn. Die Schranke für eine beschränkte Bahn darf vom Startwert abhängen. Die Beschränktheit ist bei $C$ und $S$ äquivalent, denn jeder übersprungene Zwischenwert ist das Doppelte des folgenden Werts.

**Satz exactSplit.** Zur vollständigen Collatz-Vermutung fehlt neben der universellen Schwellenüberschreitung der Ausschluss nichttrivialer positiver Zyklen. Die zweite Teilbedingung in Lean verlangt, dass bei jeder Rückkehr eines $n>1$ zu sich selbst vorher ein Wert unter $n$ auftritt. Das kleinste Element jedes Zyklus ohne 1 würde dies verletzen. Umgekehrt muss eine beschränkte positive Bahn irgendwann einen Wert wiederholen. Unter der zweiten Bedingung enthält ihr Zyklus die 1.

Beide Äquivalenzen gelten allgemeiner für jedes fest gewählte ganzzahlige $r\ge8$, wenn $n\ge2^{20r}$ und die Testschwelle $(640n+160)/(2^r-160)$ verwendet werden.

## Wie die Länge aus der Fehlerschranke verschwindet

Der [Vorgängerbeweis](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=2830128) begrenzt die Anzahl verschiedener Endwerte nach einer gemeinsamen Anzahl verkürzter Schritte. Die neue Rechnung berücksichtigt auch endliche Abschnitte, die erst später in einen Zyklus eintreten.

1. Für paarweise verschiedene $x_0,\dots,x_{t-1}$ liegen bei $r\ge3$ und $0\le j\le10$ höchstens $6\cdot2^{19r+2j}$ dieser Werte unter $2^{20r+2j}$. Die letzten $20r(r+j)$ Positionen werden separat gezählt. Für die früheren Positionen liegen die verglichenen Endwerte noch im wiederholungsfreien Abschnitt.
2. Sind diese $t$ Eingaben alle mindestens $2^{20r}$, gilt $\sum_{i<t}1/x_i\le480/2^r$. Je zehn Intervalle mit dem Faktor vier zwischen den Grenzen tragen zusammen höchstens $240/2^r$ bei. Über die folgenden Größenbereiche ergibt sich eine geometrische Reihe. Lean beweist die entsprechende ganzzahlige Aussage für $\sum_{i<t}\lfloor B/x_i\rfloor$ mit beliebigem natürlichem $B$. Für die exakte rationale Summe kann man das Produkt der Eingaben als gemeinsamen Nenner wählen.
3. Setze $Y=2^t x_t$ und $V=3^{o_t}$. Die über alle ungeraden Schritte aufgelaufenen Einsen erfüllen $3(Y-Vn)\le\sum_{i<t}\lfloor Y/x_i\rfloor$. Daraus folgt

$$ (2^r-160)Y\le2^r Vn. $$

Die Schranke hängt von der unteren Höhe ab. Es gibt keinen zusätzlichen Faktor, der mit der Zahl der Schritte wächst. Die Aussage lässt den Endwert $x_t$ zunächst frei.

4. Aus der Rekursion ergibt sich die exakte Identität

$$ A_t(n)+1+4n=(1+4x_t)\frac{2^t}{3^{o_t}}. $$

Falls kein Wert bis einschließlich $x_t$ unter $n\ge2^{20r}$ fällt und die ersten $t$ Eingaben verschieden sind, folgt

$$ (2^r-160)A_t(n)\le640n+160. $$

## Warum die Äquivalenz gilt

**Beschränkte Bahnen.** Liegt die Bahn unter einer festen positiven Obergrenze $M$, gilt $3^{o_i}n\le2^i x_i\le2^i M$. Jeder Summand ist mindestens $1/M$. Die Summe überschreitet daher jede feste Schwelle. Allein diese Richtung setzt eine Bahnschranke voraus.

**Unbeschränkte Bahnen.** Keine Zahl kann zweimal vorkommen, da die Bahn ab einer Wiederholung periodisch wäre. Also bleibt sie irgendwann dauerhaft über $2^{20r}$. Wähle den kleinsten Wert des verbleibenden Bahnteils als neuen Start. Seine Bahn fällt nie unter diesen Start und wiederholt keinen Wert. Nach der Abschätzung aus Schritt 4 kann sie die Testschwelle zu keiner Zeit überschreiten. Das widerspricht der universellen Testbedingung.

## Was die Frist tatsächlich leistet

Wird die Schwelle bei $t$ überschritten, tritt bis spätestens zum gewöhnlichen Schritt $2t$ ein Abstieg unter $n$ auf oder eine Wiederholung belegt, dass diese Bahn 1 niemals erreicht. Letzteres wäre ein Gegenbeispiel. Der Satz liefert kein solches Beispiel.

Wenn die verkürzte Bahn bei Schritt $k$ die 1 erreicht, ist die Schwelle spätestens bei $k+6$ überschritten. Der Zusatz von sechs Schritten ist für $r=8$ optimal. Für jeden Start $n=2^k$ mit $k\ge160$ beweist Lean, dass der Test erstmals bei $k+6$ anschlägt. Der erste Abstieg erfolgt hier schon nach einem Schritt. Das zeigt, warum sich die Äquivalenz nur bedingt als schneller Abstiegsalgorithmus eignet.

Eine unabhängige Rechnung mit ganzen Zahlen ergibt für $r=8$ die folgenden Beispiele. Die Schrittzahlen in der Tabelle beziehen sich ausschließlich auf $S$.

| Start | Erster Abstieg | Erste 1 | Erste Schwellenüberschreitung |
|---|---:|---:|---:|
| $2^{160}$ | 1 | 160 | 166 |
| $2^{160}+1$ | 2 | 688 | 693 |
| $2^{161}-1$ | 666 | 1 304 | 1 309 |

Zur Reproduktion genügt die Rekursion $B_0=0$, $V_0=1$, $x_0=n$. Setze $q_i=3$ bei ungeradem $x_i$, sonst $q_i=1$. Dann gelten $B_{i+1}=q_i(B_i+2^i)$ und $V_{i+1}=q_i V_i$. Der Test lautet $3B_t>(20n+5)V_t$. Die beiden letzten Tabellenzeilen sind zusätzliche Berechnungen außerhalb von Lean.

## Einordnung und Nachprüfung

Die [Diskussion zur Summierbarkeit auf MathOverflow](https://mathoverflow.net/questions/513539/) beschreibt den Zusammenhang zwischen der Arbeit von Garcia und Tal, der Seltenheit von Bahnbesuchen und der Korrektur durch die addierten Einsen. Eine wissenschaftliche Erstentdeckung beanspruchen wir nicht. Hier liegen explizite Konstanten, endliche Abschätzungen und ein in Lean geprüfter Äquivalenzbeweis vor.

Die Datei `CollatzParityBudget.lean` enthält die benötigten Vorgängerresultate und lässt sich mit Lean 4.19.0 und der Standardbibliothek prüfen. Die neuen Hauptsätze heißen distortion, limitBill, deadlineOrCycle, necessary, parityReduction, exactSplit und sharp. Die Axiomabfragen führen nur propext, Classical.choice und Quot.sound auf.

Das Projektboard enthält die sieben Codebeiträge 2832923, 2832925, 2832927, 2832928, 2832929, 2832930 und 2832933 sowie die Zusammenfassung 2832953. Der zurückgelesene Zusatzcode wurde bytegenau verglichen und mit dem Vorgänger erneut kompiliert. Es wurde kein Lösungs-PR eingereicht.

SHA-256 der vollständigen Lean-Datei  
75665ec4cb7b8523ecb7823f2d6f033ab4860be29fdbee4c5a016951a76d55cf
