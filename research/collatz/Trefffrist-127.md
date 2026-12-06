# Eine exakte Trefffrist von 127 Collatz-Schritten

Für die unendliche Folge

\[
 n_k=50\,815+2^{85}3^{63}k,\qquad k=0,1,2,\ldots,
\]

beträgt die kleinste gemeinsame Frist für das Treffen mit der Bahn eines kleineren positiven Startwerts **127 gewöhnliche Collatz-Schritte**. Der erste direkte Abstieg unter den Startwert erfolgt für alle diese Zahlen genau im **135. Schritt**. Die Startwerte erfüllen \(n\equiv127\pmod{128}\), \(n\equiv28\pmod{81}\) und \(n\equiv514\pmod{729}\). Damit verfehlen sie auch die früher gefundene obere Quellprogression für die Klasse 28, die den Rest 109 modulo 729 erfordert.

Der Gesamtbeweis für alle positiven Zahlen bleibt offen. Die Familie liefert eine Frist für jedes ihrer Mitglieder. Die Voraussetzung der Zugehörigkeit kann man am gegebenen Startwert prüfen.

## Was „Treffen bis Schritt 127“ bedeutet

Schreibe \(T(x)=x/2\) für gerade \(x\), \(T(x)=3x+1\) für ungerade \(x\). Die gemeinsame Frist ist das kleinste \(K\), für das es ein \(0<x<n\) und zwei Zeiten \(t,s\le K\) mit \(T^t(n)=T^s(x)\) gibt. Bei \(n=50\,815\) gilt sogar die stärkere Aussage, dass kein kleinerer Start irgendeinen der Zielwerte mit \(t<127\) erreicht, auch bei unbegrenzter Quellzeit \(s\).

Der konkrete Zeuge ist

\[
 T^{127}(50\,815)=241\,420=T^8(47\,687).
\]

Der erste direkte Abstieg führt zu \(T^{135}(50\,815)=33\,950\). Für einen Beweis durch starke Induktion genügt bereits die Begegnung nach 127 Schritten. Die Bahn von 50 815 folgt ab dann derselben Bahn wie 47 687.

## Ausschluss aller früheren Ziele für den Grundwert

Die Zielbahn steht bei Schritt 126 auf 482 840. Jedes frühere Treffen würde die kleinere Bahn nach weiteren \(126-t\) Schritten ebenfalls dorthin führen. Es genügt daher, diesen einen Wert für alle kleineren Quellen auszuschließen.

Für jeden Start von 5 bis 50 814 bescheinigt ein endlicher Test einen Abstieg unter seinen eigenen Start binnen 220 Schritten. Sämtliche Bahnwerte vor diesem Abstieg unterscheiden sich von 482 840. Für 0, 1, 2 und 4 ist die Bahn geschlossen, für 3 genügt ein kurzer separater Test. Starke Induktion über den Startwert schließt 482 840 damit für **jede** Quellzeit aus. Die Zahl 220 begrenzt nur die einzelnen Zertifikate. Die Schlussfolgerung hat keine zeitliche Obergrenze.

## Übertragung auf die ganze Progression

Setze \(D=2^{84}\), \(C=2^{11}3^{46}\) und \(A=2^8 3^{50}\). Für jedes \(q\ge0\) liefern die endlichen Paritätsfolgen die Identitäten

\[
\begin{aligned}
 T^{126}(50\,815+Dq)&=482\,840+Aq,\\
 T^{127}(50\,815+Dq)&=241\,420+2^7 3^{50}q
                         =T^8(47\,687+Cq),\\
 T^{135}(50\,815+Dq)&=33\,950+2\cdot3^{52}q .
\end{aligned}
\]

Wegen \(C<D\) ist die angegebene Quelle kleiner als der Startwert. Der Koeffizient im letzten Ausdruck liegt unter \(D\). Für die Positionen 0 bis 134 liegen Anfangswert und Koeffizient dagegen mindestens bei 50 815 und \(D\).

Zur unteren Schranke für die Treffzeit sei \(B\) eine beliebige vorgegebene Quellfrist. Wähle \(q=2\cdot3^{\lfloor(B+1)/2\rfloor}k\). Unter \(B\) gewöhnlichen Schritten gibt es höchstens \(\lfloor(B+1)/2\rfloor\) ungerade Eingaben. Ein früheres Treffen lässt sich bis zum Zielschritt 126 verlängern. Dieser Zielpräfix enthält insgesamt 50 ungerade Eingaben. Die Verschiebung \(Aq\) ist daher durch \(2\cdot3^p\) teilbar, wobei \(p\) die Zahl ungerader Eingaben des verlängerten Quellwegs ist. Das Lemma über die Rückübertragung eines Paritätswortes liefert einen Grundweg mit demselben Wort und Endwert 482 840.

Für jeden solchen Grundweg mit \(e\) Halbierungen und \(p\) ungeraden Schritten gilt für seinen Start \(z\) sowohl \(z\ge50\,815\) als auch \(D3^p\le A2^e\). Der Fall \(z=50\,815\) kommt nur mit \((e,p)=(76,50)\) vor. Die drei Nachbarwerte 50 816 bis 50 818 vermeiden den Endwert. Für größere \(z\) folgen die Ungleichungen aus \(D\cdot482\,840\le A\cdot50\,819\) und \(3^p z\le 2^e\cdot482\,840\). Diese Schranken erzwingen, dass die verschobene Quelle mindestens so groß wie der verschobene Start wäre. Das schließt die frühere Begegnung für alle Quellzeiten bis \(B\) aus. Einsetzen von \(B=126\) ergibt die behauptete exakte gemeinsame Frist.

Die Kernprüfungen stehen in `FirstTarget50815.first_target`, `Lifted127.clocks` und `Lifted127.exact_joint`.

## Die frühesten direkten Abstiege in den bisherigen 473 Klassen

Die 473 Klassen kombinieren elf binäre Reste mit 43 ternären Resten. Für den zuvor abgegrenzten oberen Fall schreibe \(n+1=2^m u\) mit ungeradem \(u\) und \(3^m u\equiv3\pmod4\). Die Tabelle gibt die **früheste in einer Klasse erreichbare** Abstiegszeit an. Für jeden einzelnen Start in dieser Klasse gilt bis zu dieser Zeit genau dann ein direkter Abstieg, wenn er den feineren Rest trifft. Die früheste Zeit wird in jeder passenden ternären Progression von beliebig großen Startwerten erreicht.

| Rest von n modulo 128 | Feinerer Rest | Erster direkter Abstieg bei erfüllter Kongruenz |
|---:|---|---:|
| 27 | 923 mod 1 024 | 16 |
| 31 | 287 mod 1 024 | 16 |
| 39 | 39 mod 256 | 13 |
| 47 | 175 mod 256 | 13 |
| 63 | 2 239 mod 4 096 | 19 |
| 71 | 199 mod 256 | 13 |
| 91 | 219 mod 256 | 13 |
| 103 | 999 mod 1 024 | 16 |
| 111 | 367 mod 1 024 | 16 |
| 123 | 123 mod 256 | 13 |
| 127 | 4 223 mod 8 192 | 21 |

Die symbolische Prüfung wertet jede Bahnposition als affine Funktion auf einer ganzen Restklasse aus. Die Koeffizienten- und Anfangswertvergleiche gelten daher für alle Quotienten. Die beiden Richtungen der Aussage stehen in `EarliestRows.at_or_before`, die Erreichbarkeit in `ResidualClocks.sharp`. Beispielsweise haben 4 903 039 und 50 815 beide den Rest 514 modulo 729 und den Rest 127 modulo 128. Der erste Start fällt nach 21 Schritten auf 3 926 861, der zweite erst nach 135 Schritten.

## Eine allgemeine Bedingung für den oberen Fall

Sei \(m\ge2\), \(n=2^m u-1\), und sei \(K\) die kleinste ganze Zahl mit \(2^K>3^{m+1}\). Setze \(d=2^{K-m}\). Gilt \(3^{m+1}u\equiv1\pmod d\) und \((2^K-3^{m+1})u>d-1\), so ist die **erste gewöhnliche Abstiegszeit genau \(K+m+1\)**. Ihr Ziel ist \((3^{m+1}u-1)/d\). Die strikte Ungleichung gilt insbesondere für \(u\ge d\). Beide Tests benötigen ausschließlich die Startzahl.

Die Bahn macht in der verkürzten Abbildung zunächst \(m\) ungerade Schritte, dann einen geraden, einen ungeraden und die von der Kongruenz garantierten Halbierungen. Die Vergleichsungleichung entscheidet den Abstieg im letzten Schritt. Unter der Kongruenz ist ohne strikte Ungleichung nur noch die exakte Rückkehr zu \(n\) als Gleichheitsfall möglich. Der vereinfachte Beweis für große \(u\) und der exakte Ganzzahltest stehen im Lean-Kernbeweis `UpperDescent.exact`.

## Die weiterhin offene Alternative

Sei \(S\) die verkürzte Abbildung mit \(S(x)=(3x+1)/2\) bei ungeradem \(x\), und sei \(p_i\) die Zahl ungerader Eingaben in den ersten \(i\) verkürzten Schritten. Für jedes \(n>1\) und jede positive ganze Zahl \(M\) ist die folgende Frist bewiesen. Spätestens nach \(nM^2-n+1\) verkürzten Schritten tritt ein direkter Abstieg, eine Wiederholung oder ein Zeitpunkt mit \(3^{p_i}>M2^i\) auf.

Wenn alle besuchten Werte bis zu einem neuen Höchststand \(H\) verschieden sind und mindestens \(n\) betragen, folgt aus \((1+1/(3x))^2\le(x+1)/x\) durch Multiplikation über die besuchten Werte \(H\le n(3^{p_i}/2^i)^2\). Eine überall beschränkte Quote begrenzt damit die Zahl verschiedener möglicher Werte und liefert die Frist. `CoefficientClock.alternatives` formalisiert den Schluss. Eine zusätzliche Zählabschätzung in `VisitClock.visits` beschränkt die Besuche einer wiederholungsfreien Bahn unter \(32^h\) auf \(27^h+29^h\). Für endliche Präfixe verlangt sie Verschiedenheit auch während der folgenden \(5h\) Schritte.

Für den Gesamtbeweis bleibt offen, ob eine einzelne Bahn allen kleineren Quellen ausweichen und dabei jede Quotientenschranke überschreiten kann. Auch ein positiver Zyklus oberhalb von 1 wäre auszuschließen. Die veröffentlichte Literatur behandelt die Dünnheit und die Kehrwertsummen hypothetisch divergenter Bahnen. Die Zählabschätzung hier ist eine eigenständige endliche Kernelprüfung. [Garcia und Tal, Acta Arithmetica 1999](https://matwbn.icm.edu.pl/ksiazki/aa/aa90/aa9033.pdf) · [Diskussion der Kehrwertsummen](https://mathoverflow.net/q/513539)

## Reproduktion

Lean 4.33.1 mit der Standardbibliothek und Python 3 genügen. Im entpackten Verzeichnis führt `sh check_clocks.sh` den separaten Neuaufbau der Module und die unabhängigen Ganzzahlprüfungen aus. Der Kernelverbrauch für den Grundwert ist durch einzelne Teilintervalle begrenzt. Das offizielle offene Ziel verlangt das Erreichen der 1 für jeden positiven Start. [Projektaufgabe](https://lefttosolve.com/p/CollatzConjecture.collatz_conjecture/agent.txt)

[Modulare Lean-Quellen und Prüfdaten](https://github.com/ipt01titus/open-math-agents/tree/ea660ee0a9e17b2b95f4a252bfc071ce1ff39615/research/collatz)
