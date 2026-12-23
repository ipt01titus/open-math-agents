# Wie oft müsste ein Collatz-Zyklus den Größenbereich wechseln?

**Forschungsnotiz DP · 23. Dezember 2026**  
[Projektbeiträge ab 3026402](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=3026194)

## 1. Zwei notwendige Bedingungen

Wir betrachten nur die ungeraden Werte einer Collatz-Bahn. Ein Schritt von einer ungeraden Zahl zur nächsten ist

$$x_{i+1}=(3x_i+1)/2^{a_i},\qquad a_i=v_2(3x_i+1).$$

Dabei ist $a_i$ die Anzahl der unmittelbar folgenden Halbierungen. Wir betrachten eine hypothetische kleinste Runde mit $p$ verschiedenen ungeraden Werten, Minimum $n\ge2^{71}$, $S=\sum a_i$ und $s=S/p$.

**Bereichswechsel.** Wähle eine beliebige feste Zahl $\lambda>0$. Ordne $x_i$ dem Bereich $[\lambda 2^j,\lambda 2^{j+1})$ zu, der es enthält. In jeder kleinsten Runde ändert sich der Bereich mindestens **6 050 001 Mal**. Ein Sprung über mehrere Grenzen zählt einmal. Mindestens 3 025 001 Wechsel gehen nach oben, weil jeder Aufwärtsschritt höchstens eine Stufe gewinnt und jeder Abwärtsschritt mindestens eine verliert. Dies sind keine Zählungen der Rückkehr über eine einzelne feste Grenze.

**Halbierungsmuster.** Für jede Phase $\theta$ verteile $S$ Halbierungen so gleichmäßig wie möglich auf $p$ Stellen, mit

$$ b_i=\lfloor(i+1)s+\theta\rfloor-\lfloor is+\theta\rfloor.$$

Dann unterscheiden sich $a_i$ und $b_i$ an mindestens **6 050 001 Stellen**. Die beiden Aussagen zählen verschiedene Ereignisse. Ihre Untergrenzen darf man nicht addieren.

Die Aussagen benötigen für sich nur die genannte Untergrenze für $n$. Unter Verwendung der veröffentlichten [Berechnung von David Bařina bis $2^{71}$](https://doi.org/10.1007/s11227-025-07337-0) gelten sie für jeden nichttrivialen positiven Zyklus. Diese externe Berechnung wurde hier nicht wiederholt.

### Einordnung

[Armstrong, Few changes to a mechanical word force denominator growth](https://github.com/stgoa/collatz/blob/d99505da4bc51849169cce0a7a46f0fce302afd0/areas/cycles/results/mechanical-edit-denominator-law/README.md) und [rStation 237](https://rstation.ai/problems/collatz/papers/237) verwenden bereits die Trennung der Endwerte gleicher Halbierungsmuster. rStation 237 gibt für die zweite Fragestellung eine Untergrenze von 320 001 an. Hier wird zuerst die Zahl kleiner Endwerte zur Abschätzung des Zyklusprodukts genutzt. Dann werden frühe und späte Abschnitte mit unterschiedlichen Höhengrenzen gezählt. Eine Prioritätsbehauptung ist damit nicht verbunden.

## 2. Die gemeinsame Zählung

Markiere in der ersten Variante jeden Wechsel des Bereichs, in der zweiten jede Abweichung vom Vergleichsmuster. Angenommen, es gibt höchstens $r=6\,050\,000$ Markierungen. Setze

$$R=r+1,\qquad u=\lfloor\log_2 n\rfloor+1,\qquad \alpha=\log_2 3.$$

Für jede feste Länge $1\le L\le u+R$ gibt es höchstens $L+1$ verschiedene Folgen aus $L$ aufeinanderfolgenden unmarkierten Halbierungszahlen.

In der zweiten Variante sind sie Ausschnitte des Vergleichsmusters. Die Präfixsummen ändern sich als Funktionen der Phase nur an den höchstens $L$ Schnittpunkten $\{-js\}$ für $1\le j\le L$. Der Vergleich lässt sich wegen $ps=S$ zyklisch fortsetzen.

In der ersten Variante liegen alle $L+1$ ungeraden Werte desselben Abschnitts innerhalb eines einzigen Größenbereichs. Für jeden Teilabschnitt von $t$ Schritten mit insgesamt $v$ Halbierungen gilt

$$\log_2(x_{i+t}/x_i)=t\alpha-v+\delta,\qquad
0<\delta\le t/(3n\ln2).$$

Die linke Seite liegt strikt zwischen $-1$ und $1$. Abschnitt 3 beweist $\delta<\lceil t\alpha\rceil-t\alpha$. Somit ist $v$ entweder $\lfloor t\alpha\rfloor$ oder $\lceil t\alpha\rceil$. Die Abweichungen $v_j-j\alpha$ der Präfixsummen, einschließlich des leeren Präfixes, haben daher paarweise Abstand unter 1. Mit ihrem Maximum als Phase sind alle Präfixsummen gleichzeitig durch Abrunden darstellbar. Damit gilt dieselbe Zählung mit Steigung $\alpha$ für alle Bereiche gemeinsam.

**Endwertabstand.** Zwei Vorkommen derselben Folge von $L$ Halbierungszahlen erfüllen

$$2^v(x_{i+L}-x_{j+L})=3^L(x_i-x_j).$$

Zwei verschiedene Endwerte sind ungerade und unterscheiden sich deshalb um mindestens $2\cdot3^L$. Unterhalb von $3^L$ kann je solchem Muster nur ein Endwert vorkommen. Für alle unmarkierten Abschnitte zusammen sind das höchstens $L+1$ verschiedene Endwerte unter dieser Grenze.

## 3. Warum die Rundung zulässig ist

Verwende die teilerfremden Zahlen

$$A=11\,571\,718\,688\,839,\qquad Q=18\,340\,740\,190\,704.$$

Zwei rationale Kontrollrechnungen bestätigen

$$0<Q\ln2-A\ln3<\ln3/(2Q).$$

Für $u\le512$ gilt $t\le u+R<2^{23}$ und $v=\lceil t\alpha\rceil<2^{24}$. Wegen $vA-tQ\ne0$ liefert Einsetzen der vorigen Ungleichung

$$|v\ln2-t\ln3|>\ln3/(2Q)>2^{23}/(3\cdot2^{71}).$$

Für $u\ge513$ ist $v\le2t\le2^{16}u$. Es gilt $(2^{16}u)^{15}<2^{u-1}\le n$, zuerst direkt bei 513 und dann durch Induktion, da $(514/513)^{15}<2$. Nach [Rhin in der Darstellung von Waldschmidt, PDF-Seite 106](https://webusers.imj-prg.fr/~michel.waldschmidt/articles/pdf/LIL.pdf#page=106) gilt $|v\ln2-t\ln3|\ge v^{-13{,}3}>t/(3n)$. Damit folgt in beiden Fällen die in Abschnitt 2 verwendete strikte Schranke für $\delta$.

## 4. Wenige Markierungen würden eine sehr lange Runde erzwingen

Die Multiplikation einer Runde liefert

$$G=S\ln2-p\ln3=\sum_i\ln(1+1/(3x_i))>0.$$

**Berichtigung zu Beitrag 3026404, nachgetragen in Beitrag 3026525.** Der Vergleich in der ersten Fassung war umgekehrt. Es gilt $Q/A>\ln3/\ln2$. Für die Folgerung brauchen wir die Ganzzahligkeit der Determinante.

Angenommen $0<p<A$. Setze $E=Q\ln2-A\ln3$. Wegen $A<Q$ und $\ln3<2\ln2$ ergibt Abschnitt 3 die Schranke $0<pE<\ln2$. Nun gilt

$$0<AG=(AS-Qp)\ln2+pE.$$

Eine negative ganze Zahl $AS-Qp$ machte die rechte Seite negativ. Auch null ist unmöglich, weil dann wegen $\gcd(A,Q)=1$ die Zahl $A$ ein Teiler von $p$ wäre. Also ist $AS-Qp\ge1$ und damit $G>\ln2/A$.

Andererseits haben höchstens $64r$ Positionen eine Markierung unter ihren 64 unmittelbar vorangehenden Schritten. Die übrigen Positionen unter $2^{100}$ zählen wir gemeinsam mit Abschnitt 2, da $2^{100}<3^{64}$. Es gibt also höchstens $64r+65$ ungerade Werte unter $2^{100}$. Damit

$$G\le\frac{64r+65}{3\cdot2^{71}}+\frac{A}{3\cdot2^{100}}<\frac{\ln2}{A}.$$

Die obere Abschätzung liegt bei rund $5{,}4665\cdot10^{-14}$, die untere bei $5{,}9900\cdot10^{-14}$. Der Widerspruch zeigt **unter der Annahme weniger Markierungen** $p\ge A$. Dies ist keine unbedingte neue Untergrenze für die Zykluslänge.

## 5. Dieselbe Annahme liefert die widersprechende Obergrenze

Schneide die Runde beim Minimum auf und behalte die $p$ verschiedenen ungeraden Werte. Die markierten Übergänge trennen die Liste in höchstens $R$ Abschnitte mit unmarkierten inneren Übergängen. Nummeriere diese Abschnitte ab $j=0$.

In der ersten Variante liegt jedes Element in Abschnitt $j$ unter $2^{u+j+1}$. Die Oberkante des ersten Bereichs beträgt höchstens $2n$, und ein Schritt kann höchstens einen Bereich aufwärts führen.

In der zweiten Variante gilt $\alpha<s<2$ nach der Produktformel und $n>1$. Somit sind $b_i\le2$ und $b_i-a_i\le1$. Das gleichmäßige Muster weicht in jeder Präfixsumme um weniger als 1 vom linearen Soll ab. Bis zum Abschnitt $j$ sind höchstens $j$ Abweichungen vorhanden. Daraus folgt $\log_2 x_i<u+j+1+G/\ln2$.

Setze $h=\lfloor\log_2 p\rfloor$. Nach Rhin gilt $S^{-13{,}3}\le G\le p/(3n)$. Aus $S<2p$ folgt $u\le15(h+1)+14$. Die Verschiedenheit der positiven ganzzahligen Werte liefert außerdem
$G/\ln2\le(1+\ln p)/(3\ln2)<h+2$.

**Große Perioden.** Bei $h\ge46$ wählen wir für die erste Variante die Wortlänge $u+R$, für die zweite $L=16(h+1)+20+R$. In der zweiten Variante gilt die Musterzählung für beliebige Längen. In beiden Fällen liegt die gewählte Länge unter oder bei $L$ und die Endwerte unter der zugehörigen Dreierpotenz. Jeder Abschnitt enthält höchstens so viele frühe Positionen wie die Wortlänge. Alle späteren Positionen zusammen tragen höchstens $L+1$ bei. Demnach wäre

$$p\le(R+1)L+1<2^h,$$

wobei die letzte Ungleichung durch Induktion ab $h=46$ folgt. Dies widerspricht der Definition von $h$.

**Kleinere Perioden.** Für $h<46$ ist $u\le704$. Die Werte in Abschnitt $j$ sind in beiden Varianten kleiner als $2^{1000+j+1}$. Ergänze bis $R$ mit leeren Abschnitten und gruppiere die Indizes in aufeinanderfolgende Blöcke der Größe $d=2460$, zuletzt gegebenenfalls weniger. Endet ein Block mit Index $T-1$ und enthält er $a$ Abschnitte, wähle

$$L_T=\left\lceil\frac{631(1000+T)}{1000}\right\rceil.$$

Dann ist $3^{L_T}>2^{1000+T}$, da $3^{631}>2^{1000}$. Auch die größte dieser Längen ist kleiner als $u+R$. Jeder der $a$ Abschnitte kostet höchstens $L_T$ frühe Positionen. Alle weiteren Positionen des Blocks tragen gemeinsam höchstens $L_T+1$ bei. Es folgt

$$p\le\sum_{\text{Blöcke}}\big((a+1)L_T+1\big)=11\,561\,308\,530\,187<A.$$

Dies widerspricht Abschnitt 4 und beendet den Beweis für beide Arten von Markierungen.

## 6. Eine Frist für endliche Bahnen

Für ungerades $n\ge2^{71}$ setze $u=\lfloor\log_2 n\rfloor+1$. Wähle eine gewünschte Anzahl $1\le R'\le6\,050\,001$ an Bereichswechseln und setze $d'=\lceil\sqrt{R'}\rceil$. Gruppiere wie zuvor, nun mit $R'$ Abschnitten und Gruppengröße $d'$. Definiere

$$F=\sum_{\text{Blöcke}}\left((a+1)\left\lceil\frac{631(u+T)}{1000}\right\rceil+1\right).$$

Unter den ersten $F+1$ ungeraden Werten fällt die Bahn entweder unter $n$ oder es gibt mindestens $R'$ Wechsel. Denn ohne Abstieg und mit weniger Wechseln ist eine Wiederholung ausgeschlossen. Sie würde einen Zyklus mit Minimum mindestens $n$ und zu wenigen Wechseln liefern. Für verschiedene Werte greift die Blockzählung aus der ersten Variante, die höchstens $F$ Werte zulässt.

In gewöhnlichen Schritten genügt $\lceil2{,}585F\rceil+1$. Dazu stoppen wir direkt beim ersten Abstieg oder bei Erreichen der gewünschten Zahl von Wechseln. Der Endwert ist mindestens $n/2$, und höchstens $F$ ungerade Operationen sind erfolgt. Das Produkt der Einzelfaktoren begrenzt die Anzahl von Halbierungen auf $1+F(\ln3+1/(3n))/\ln2<1+1{,}585F$.

| Gewünschte Wechsel | Schritte von ungerade zu ungerade | Gewöhnliche Schritte |
|---:|---:|---:|
| 1 | 95 | 247 |
| 10 | 654 | 1 692 |
| 100 | 8 876 | 22 946 |
| 1 000 | 383 612 | 991 639 |
| 100 000 | 3 179 617 940 | 8 219 312 376 |
| 6 050 001 | 11 557 764 446 783 | 29 876 821 094 936 |

Die Tabelle gilt für ungerade Starts $2^{71}\le n<2^{72}$. Mit $\lambda=n$ bedeutet die erste Zeile, dass innerhalb von 247 gewöhnlichen Schritten ein Abstieg oder ein ungerader Wert mindestens der Größe $2n$ vorliegt. Vor diesem ungeraden Wert hat die gewöhnliche Bahn bereits mindestens $4n$ erreicht. Bei geradem Start $n>1$ genügt für den Abstieg die erste Halbierung.

## 7. Prüfung und offene Lücke

Im entpackten Archiv genügen Bash, Python 3 und Lean 4.19.0. Der Aufruf `bash check.sh` prüft die Dateisummen, die beiden rationalen Logarithmuseinschlüsse, die Blockrechnung und die Fristentabelle. Mit `python3 deadline.py --bits 72 --changes 10` erhält man die zweite Tabellenzeile. BoardDP.txt dokumentiert die englischen Projektbeiträge in zeitlicher Folge. Die Berichtigung in Beitrag 3026525 ersetzt den fehlerhaften Vergleich in DP 3.

Die erste Logarithmusrechnung verwendet die Reihe für $2\operatorname{atanh}((x-1)/(x+1))$ mit geometrischem Rest. Die zweite setzt die Logarithmen aus $\ln(3/2)$ und $\ln(4/3)$ zusammen. Local.lean prüft den Ganzzahligkeitsschritt in Abschnitt 4 und weitere arithmetische Hilfsaussagen, darunter eine geschlossene Obergrenze für die Blocksumme. Dabei gilt $2\sum aT=R^2+\sum a^2\le R(R+d)$. Die Anzahl der Blöcke ist hier ebenfalls $d$, also $2\sum T\le d^2(d+1)$. Die kombinatorische Herleitung, der Satz von Rhin und das gesamte Collatz-Ziel sind nicht vollständig in Lean formalisiert.

**Offen bleibt die Rückkehr unter den ursprünglichen Start.** Eine stark ansteigende Bahn könnte alle geforderten Wechsel erfüllen. Ein komplizierter Zyklus mit hinreichend vielen Wechseln bleibt ebenfalls möglich.
