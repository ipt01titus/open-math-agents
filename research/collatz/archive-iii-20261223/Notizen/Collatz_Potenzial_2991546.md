# Collatz · Eine in Lean geprüfte Schranke für den ersten Koeffizienten unter eins

**Forschungsnotiz CN · 22. Dezember 2026**

## Was der Satz leistet

Ein verkürzter Collatz-Schritt $T$ halbiert eine gerade Zahl und bildet eine ungerade Zahl $y$ auf $(3y+1)/2$ ab. Seien $x$ der Startwert und $s$ die Zahl der ungeraden Eingänge in den ersten $h$ Schritten. Der Koeffizient des Startwerts ist $3^s/2^h$. Bei einem Koeffizienten unter eins kann der aufsummierte Beitrag der Eins in der ungeraden Regel einen Abstieg zunächst noch verhindern.

**Hauptsatz (CN.firstCapCN).** Sei $h$ der erste Zeitpunkt, zu dem $3^s<2^h$ gilt. Falls der Endwert $T^h(x)$ noch mindestens $x$ beträgt, gilt

$$
\boxed{\quad x\le\frac{(5123s+2451)\,3^s}{20736\,(2^h-3^s)}.\quad}
$$

Diese notwendige Bedingung gilt ohne obere Grenze für $h$ und ohne Mindestgröße für $x$. Lean prüft die ganzzahlige Form nach Multiplikation mit dem positiven Nenner. Der Satz macht keine Annahme über empirisch geprüfte Startbereiche.

**Was offen bleibt.** Der Satz setzt voraus, dass der Koeffizient irgendwann unter eins fällt. Er liefert keine garantierte Frist dafür. Bei sehr kleinem relativem Abstand zwischen $2^h$ und $3^s$ kann die rechte Seite zudem groß sein. Die Collatz-Vermutung bleibt offen.

## 1. Dreißig Folgerungen für konkrete Zeitbereiche

Für jede Zeile gilt der folgende Satz. Beginnt die Bahn bei $x\ge X$ und fällt ihr Koeffizient bis einschließlich Schritt $H-1$ unter eins, dann fällt auch die Bahn spätestens beim ersten solchen Schritt unter $x$. Es wird keine Obergrenze für den Zeitpunkt des ersten Unterschreitens behauptet.

| Lean-Satz | Startwert mindestens $X$ | Bis einschließlich Schritt $H-1$ |
|---|---:|---:|
| CNS.horizon0 | 160.753.510.690.136.886.501 | 114.208.327.603 |
| CNS.horizon1 | 3.230.400.749.045.690.898.493 | 217.976.794.616 |
| CNS.horizon2 | 37.809.219.260.700.396.380.502 | 1.411.629.234.714 |
| CNS.horizon9 | 20.270.559.568.785.303.948.710.985 | 18.340.740.190.703 |
| CNS.horizon10 | 221.676.278.911.303.496.299.891.787 | 101.470.897.268.920 |
| CNS.horizon29 | 13.359.081.772.136.935.154.293.848.804.246 | 18.996.543.533.209.990 |

Alle 30 Fälle stehen in der beigefügten Tabelle und in CollatzCNS.lean. Bei gleichem Zeitbereich von 217.976.794.616 Schritten sinkt die in Lean geprüfte Mindestgröße aus CJ.thirdCJ von 4.358.487.209.795.430.953.243 auf 3.230.400.749.045.690.898.493. Das entspricht einer Verringerung um rund **25,88 %**. Dieser Prozentsatz bezieht sich ausschließlich auf die Startwertschwelle.

Die frühere Arbeit CM bleibt bei der ersten Zeile numerisch stärker. Sie kommt bis Schritt 114.208.327.603 bereits mit dem Startwert 134.379.715.838.024.040.176 aus, benötigt dafür aber eine gesonderte Zählrechnung außerhalb von Lean. Bei CN sind alle 30 Folgerungen einschließlich der konkreten Zahlen in Lean geprüft. Die höheren Zeitgrenzen gelten jeweils ab höheren Startwerten.

## 2. Wie die Tabelle von 577 Zuständen entsteht

Setze $y_i=T^i(x)$, bezeichne mit $s_i$ die bis dahin abgeschlossenen ungeraden Schritte und schreibe $D_i=2^i$, $L_i=3^{s_i}$. Solange $i<h$, gilt $D_i\le L_i$. Der Index

$$j_i=\left\lfloor576\,D_i/L_i\right\rfloor$$

liegt also zwischen 0 und 576. Im geraden Fall verdoppelt sich $D_i/L_i$. Im ungeraden Fall wird das Verhältnis mit $2/3$ multipliziert. Daher gibt es pro Rechenregel höchstens zwei mögliche Folgeindizes.

| Eingang | Möglicher Folgeindex $j'$ für $j=j_i$ |
|---|---|
| gerade | $2j$ oder $2j+1$ |
| ungerade | $\lfloor 2j/3\rfloor$ oder $\lfloor(2j+1)/3\rfloor$ |

Die Tabelle $V$ enthält nichtnegative ganze Zahlen und ist oberhalb von 576 gleich null. Am Start gilt $V(576)=2451$. Für alle 577 Ausgangsindizes sind vier Ungleichungen zu prüfen. Bei geradem Eingang gilt für beide Möglichkeiten $V(j')\le V(j)$. Bei ungeradem Eingang gilt für beide Möglichkeiten

$$V(j')+12\min(j+1,576)\le V(j)+5123.$$

Die 577 Werte stehen in CollatzCNO.lean als Ziffern einer einzigen Zahl zur Basis 4096. CNO.upper überprüft die Bedingungen mit dem Lean-Kernel. Die Funktion $V$ wird nur für die Rechnung benötigt. Die 577 Zustände beschreiben keine 577 konkreten Collatz-Zahlen.

### Die Wirkung des additiven Terms

Betrachte $A_i=D_i y_i/L_i$. Bei geradem Eingang ändert sich $A_i$ nicht. Bei ungeradem Eingang gilt exakt

$$A_{i+1}=A_i+\frac{D_i}{3L_i}.$$

Die Zunahme von $20736A_i$ ist daher $6912D_i/L_i$. Sie ist höchstens $12\min(j_i+1,576)$. Die Ungleichungen für $V$ zeigen, dass $20736A_i+V(j_i)$ bei einem geraden Schritt nicht wächst und bei einem ungeraden Schritt höchstens um 5123 zunimmt. Summieren liefert

$$20736\,D_h y_h + V(j_h)L_h
\le (20736x+5123s_h+2451)L_h.$$

Dies ist CN.budgetCN. Auch der letzte Schritt ist erfasst, da die Bedingung $D_i\le L_i$ nur vor dem Schritt benötigt wird. Mit $y_h\ge x$ und $V(j_h)\ge0$ folgt die angegebene Schranke.

### Wie weit sich diese Tabelle verbessern lässt

Ersetze in den vier Bedingungen 12 durch eine positive ganze Skalierung $r$ und 5123 durch eine ganze Zahl $c$. Der geschlossene Weg

$$
511,341,227,455,303,202,405,270,541,361,
241,483,322,215,431,287,575,383,255,511
$$

enthält 19 Übergänge, davon 12 nach der ungeraden Regel. Die Summe von $\min(j+1,576)$ über diese 12 Übergänge ist 5123. Beim Aufaddieren fallen alle Werte der Hilfsfunktion weg. So folgt $5123r\le12c$. Die Tabelle erreicht Gleichheit. CNO.lower und CNO.upper belegen zusammen, dass der normalisierte Faktor $5123/6912\approx0{,}741175$ für genau diese vier Bedingungen optimal ist.

Der Weg ist **kein Collatz-Zyklus**. Das exakte Verhältnis $D/L$ würde über die 19 Schritte mit $2^{19}/3^{12}$ multipliziert, also mit einem Faktor ungleich eins. Die Rundung lässt Übergangsfolgen zu, die nicht wiederholt mit demselben exakten Verhältnis realisierbar sind. Für eine Verbesserung muss man beispielsweise zusätzliche Information über das Verhältnis innerhalb eines Intervalls behalten.

## 3. Von der allgemeinen Schranke zu den 30 Zahlenpaaren

Gesucht ist eine Abstiegsgarantie, die nur von einer Startwertschwelle $X$ und einer Schrittgrenze $H$ abhängt. Dazu betrachtet man im Widerspruchsfall den ersten Koeffizienten unter eins ohne bisherigen Abstieg. Aus CJ.wedgeCJ folgt für alle hier betrachteten Startwerte $s\ge P=6\,586\,818\,670$. Wähle eine positive Hilfszahl $N$ mit

$$(5123P+2451)N\le6912XP.$$

Für $x\ge X$ und $s\ge P$ liefert der Hauptsatz dann

$$\frac{2^h}{3^s}\le 1+\frac{s}{3N}\le\left(1+\frac1{3N}\right)^s.$$

Die zweite Ungleichung ist die Bernoulli-Ungleichung. CN.effective beweist die äquivalente ganzzahlige Form $2^h N^s\le(3N+1)^s$.

Mit positiven ganzen Zahlen $a,b,c,d$ genügen nun drei Vergleiche

$$bc-ad=1,\qquad(3N+1)^a<2^b N^a,\qquad 2^d<3^c.$$

Aus dem mittleren Vergleich folgt $s/h>a/b$, denn sonst stünde die vorherige Abschätzung im Widerspruch dazu. Der rechte Vergleich und $3^s<2^h$ liefern $s/h<c/d$. Also sind $bs-ah$ und $ch-ds$ positive ganze Zahlen. Die Identität

$$h=d(bs-ah)+b(ch-ds)\ge b+d$$

schließt jeden solchen Fall vor $H=b+d$ aus. CN.barrierCN erledigt auch die Auswahl der ersten Kontraktion, wenn ein späteres Unterschreiten gegeben ist.

Die sehr großen Potenzen werden in Lean über die in CJ bewiesenen ganzzahligen Intervallabschätzungen geprüft. Die Python-Datei generate.py sucht geeignete Parameter und erzeugt die 30 Lean-Sätze. Jeder einzelne Satz enthält die zu prüfenden Daten. Seine Gültigkeit hängt nicht von der Korrektheit des Generators ab.

## 4. Wiederholungen und die verbleibende Beweisaufgabe

CNR.reduceCN liefert eine weitere Reduktion für beliebige positive Startwertschwellen und beliebige Zeitgrenzen. Es genügt, erste Kontraktionen zu behandeln, bei denen keine zwei gleichen Bahnwerte in einem Abstand von weniger als der vollen betrachteten Länge vorkommen.

Angenommen, unter allen Startwerten oberhalb oder gleich der gewählten Schwelle gäbe es einen zeitlich kürzesten Gegenfall. Eine kürzere Wiederholung darin würde einen geschlossenen Umlauf bilden. Wähle dessen kleinsten Wert als neuen Startwert. Er liegt noch mindestens auf der Schwelle, und die Bahn fällt während des Umlaufs nicht darunter. Da die Eins bei ungeraden Schritten einen positiven Beitrag liefert, muss der lineare Koeffizient über den gesamten Umlauf kleiner als eins sein. Damit hätte man einen zeitlich kürzeren Gegenfall. Dies ist ein Widerspruch. Eine Rückkehr vom Start zum Endpunkt genau nach der vollen Länge ist weiterhin möglich.

Für den Gesamtbeweis bleiben zwei Fragen. Wie erzwingt man für jeden Startwert über 1 überhaupt eine erste Kontraktion oder ein Treffen mit einer kleineren Startbahn? Und wie behandelt man bei einer Kontraktion die Fälle, in denen der relative Abstand der Potenzen so klein wird, dass die Schranke noch keinen Abstieg erzwingt? Insbesondere darf man zu einem festen Startwert nicht einfach eine Zeile mit beliebig großem $H$ auswählen, weil damit auch $X$ wächst.

## 5. Nachprüfung und Veröffentlichung

Das Archiv enthält sieben Lean-Module, den Generator, die separate unabhängige Zahlenprüfung, die Ausgaben von Lean und die zurückgelesenen Projektbeiträge.

1. Im entpackten Archiv mit Lean 4.19.0, Std, Python 3, Bash und diff den Befehl **bash check.sh** ausführen. In einem leeren temporären Verzeichnis erzeugt das Skript die 30 Sätze neu, vergleicht sie bytegenau und kompiliert die sieben Module in Abhängigkeitsreihenfolge. Die Axiomausgaben werden mit den archivierten Protokollen verglichen.
2. **python3 audit.py** prüft alle 2.308 lokalen Ungleichungen, den 19-Schritte-Weg und die 30 Parametersätze unabhängig mit ganzzahligen und rationalen Rechnungen. Der Vergleich der Potenzen verwendet rationale Einschließungen der Logarithmen. Für $z=1/(3N)$ genügt die obere Schranke $\ln(1+z)\le z-z^2/2+z^3/3$.
3. In rows.txt stehen die Spalten in der Reihenfolge Index, $a,b,c,d,N,X,H$. Die separate CSV-Datei führt zusätzlich die inklusive Grenze $H-1$ auf. Große ganze Zahlen sollten in Tabellenkalkulationen als Text importiert werden, damit die letzten Ziffern erhalten bleiben.

Die Prüfungen liefen ohne Fehler. In den geprüften Axiomausgaben erscheinen ausschließlich propext, Classical.choice und Quot.sound oder Teilmengen davon. Das mathematische Ziel verlangt einen Besuch der 1 für jede positive ganze Zahl nach gewöhnlichen Collatz-Schritten. CI.speed zeigt, dass $h$ verkürzte Schritte genau $h+s$ gewöhnlichen Schritten entsprechen. CI.compress gibt die Rückrichtung für einen Besuch der 1. Für 1 sind null Schritte erlaubt, 0 ist ausgeschlossen.

Am 22. Dezember 2026 wurden elf Beiträge auf dem [Projektboard](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=2991440) veröffentlicht und zurückgelesen. BoardCN.txt enthält die Nummern und Texte. Die 30 Sätze sind über ihren Generator auf dem Board reproduzierbar und als vollständige Lean-Datei im Archiv enthalten. Das Ergebnis ist ein Zwischenstand ohne Lösungs-PR. Eine Neuheit gegenüber der gesamten Fachliteratur wird nicht beansprucht.

Weitere Bezugspunkte sind die [Originalaufgabe und Definition](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Wikipedia/CollatzConjecture.lean#L53), die [Projektvorgaben](https://lefttosolve.com/join.txt) und die [Vorarbeit CM](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=2990923). Die verwendeten Vorarbeiten CI, CJ und CK sind im Archiv enthalten.
