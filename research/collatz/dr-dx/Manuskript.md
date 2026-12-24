# Anstiegsfolgen und der erste Besuch bei 1 in der Collatz-Iteration

Arbeitsfassung 14 vom 24. Dezember 2026 · DR–DX mit Erweiterungen DY bis EM

**Zusammenfassung.** Wir untersuchen die Zahl der Anstiege außerhalb einer längsten zusammenhängenden Anstiegsfolge. Eine ganzzahlige Ungleichung zertifiziert, dass eine Bahn die 1 bereits erreicht hat. Für jede vorgegebene maximale Verzögerung dieses Zertifikats konstruieren wir eine endliche, vollständige Rückwärtssuche ohne vorgegebene Schranke für den Startwert. Der Abbruchbeweis benötigt weder die Collatz-Vermutung noch einen quantitativen Teilraumsatz. Die Frage, ob jede positive Bahn das Zertifikat irgendwann erfüllt, bleibt offen. Für den separaten Dichteschritt des Projekts leiten wir eine notwendige Bedingung für ein kleinstes zu 3 teilerfremdes Gegenbeispiel her. Sie nutzt einen Treffpunkt zweier Bahnen mit verschiedenen Schrittzahlen. Eine Bildabschätzung kontrolliert den Dichtebeitrag beliebig langer Partnerwege. Damit lassen sich die Grenzen zweier konkreter Übertragungsregeln ohne Zeitannahme bestimmen. Für rein ungerade Partnerwege genügt an jeder relevanten Zielzeit die Prüfung einer einzigen Länge. Bei genau einer geraden Eingabe und einem abschließenden ungeraden Block ist die Länge dieses Blocks eindeutig bestimmt. Bei beliebig vielen geraden Eingaben und hinreichendem Vorsprung genügt für jede offene Zielzeit eine endliche Partnersuche mit nur einer Länge je Anzahl gerader Eingaben. Zusammen mit den bisherigen Regeln schließen die Wege mit bis zu zwei geraden Eingaben mindestens 52,4426 % des Bereichs des Dichteschritts als Ort des kleinsten zu drei teilerfremden Gegenbeispiels aus.

## 1. Gemeinsame Definitionen

Die [Projektaufgabe](https://lefttosolve.com/p/CollatzConjecture.collatz_conjecture/agent.txt) fragt wie die [Originalformulierung](https://en.wikipedia.org/wiki/Collatz_conjecture) nach einem Besuch bei 1 für jeden positiven ganzzahligen Start. Die gewöhnliche Abbildung halbiert gerade Zahlen und bildet ungerade auf das Dreifache plus eins ab. Gerade Starts erreichen nach endlich vielen Halbierungen eine ungerade Zahl. Beginne bei ungeradem $y=y_0\ge3$ und setze
$$a_i=v_2(3y_{i-1}+1),\qquad y_i=(3y_{i-1}+1)/2^{a_i}\quad(i\ge1).$$
Eine erste 1 kann nur am Ende eines solchen Übergangs stehen. Jeder gruppierte Übergang entspricht genau $1+a_i$ gewöhnlichen Schritten. Der Start 1 selbst hat Trefferzeit null. Wir setzen an der 1 mit $a_i=2$ fort. Ein Beispiel ist $3\to5\to1$ mit Exponenten 1 und 4, insgesamt sieben gewöhnlichen Schritten.

Für die ersten $m$ Übergänge seien $R_m$ die Zahl der Anstiege ($a_i=1$), $L_m$ die Länge einer längsten Anstiegsfolge (sonst null), $F_m=R_m-L_m$ und $X_m=\sum_{i=1}^m\max(0,a_i-2)$. Auch bei Gleichstand ziehen wir nur eine Folge ab. Schreibe $\alpha=\log_2 3$, $\mu=\alpha-1$, $\delta=2-\alpha$ und $p_0=\log_2(y+1)$. Die erste Trefferzeit in ungeraden Übergängen sei $\tau$, gegebenenfalls unendlich.

## 2. Von der Blocklänge zum Zertifikat

**Einzelblock aus DR.** Beginnt ein Block der Länge $L$ nach $s$ Übergängen bei $u$ und endet bei $v$, dann ist $2^L(v+1)=3^L(u+1)$. Somit gilt $2^{L+1}\mid u+1$. Da jeder Schritt den um eins erhöhten Wert höchstens mit $3/2$ multipliziert, folgt $L+1\le p_0+\mu s$. Für $s+L\le m$ ergibt dies bereits $\alpha L\le\mu m+p_0-1$. Mehrere disjunkte Blöcke erfordern zusätzliche Argumente.

**Satz 1 (DX).** Solange $y_0,\ldots,y_m$ alle größer als 1 sind, gilt
$$4^m\,2(y_m-1)<3^{m+F_m}(y+1)^2.$$
Beweis. Schreibe für einen Schritt $u\to v$ den Indikator $b=[a=1]$. Es gelten
$$4(v+1)^2\le3^{1+b}(u+1)^2,\qquad4(v-1)\le3^{1+b}(u-1).$$
Für Anstiege folgt dies aus $2v=3u+1$ und $u\ge3$. Sonst ist $4v\le3u+1$ und aus $v\ge3$ folgt $6(v+1)\le5(u+1)$ (für $u=4$ direkt, für $u\ge5$ durch Einsetzen). Multipliziere vor einem längsten Block die quadratische, danach die lineare Schranke. Innerhalb des Blocks gilt nach der Teilbarkeit oben
$$4^L\,2(v-1)<4^L\,2(v+1)\le3^L(u+1)^2.$$
Multiplikation ergibt den Satz, auch für den leeren Block.

**Folgerung.** Wenn $3^{m+F_m}(y+1)^2\le4^{m+1}$, so ist $\tau\le m$. Denn sonst wäre $2(y_m-1)\ge4$. Bei endlichem $\tau$ ist der erste erfolgreiche Testzeitpunkt
$$m_*=\left\lceil(\alpha F_\tau+2p_0-2)/\delta\right\rceil.$$
Beim Anhängen wächst $F$ nie um weniger als null, nach dem Treffer bleibt es konstant. Damit ist der Test am angegebenen Zeitpunkt erfüllt, und jeder Erfolg muss bei oder nach $\tau$ liegen, wo dieselbe Formel eine untere Schranke ist. Wir untersuchen $m_*-\tau$ nur bei endlichem $\tau$.

### 2.1 Äquivalenz mit der gewöhnlichen Iteration (EA)

**Satz 1a.** Die Collatz-Vermutung ist äquivalent zur folgenden Aussage. Für jede positive ungerade Zahl $x$ gibt es ein $m\ge0$, sodass für jede gültige Exponentenliste $w$ der Länge $m$ ab $x$ gilt
$$3^{m+R_m-L_m}(x+1)^2\le4^{m+1}.$$
Gültigkeit verlangt positive ungerade Werte und $2^{a_i}y_i=3y_{i-1}+1$ mit $a_i\ge1$. Für jedes $m$ existiert eine solche Liste, wie wiederholtes Entfernen aller Zweierfaktoren zeigt. Der Test ist daher nie aufgrund einer leeren Menge von Listen erfüllt.

**Hinrichtung.** Ist die 1 im gewöhnlichen Schritt $t$ erreicht, bleiben alle späteren gewöhnlichen Werte in $\{1,2,4\}$. An ungeraden Übergangsanfängen ab diesem Zeitpunkt steht also nur die 1, und es erfolgen keine Anstiege mehr. Folglich ist $R_m\le t$ für jede Länge. Die grobe Wahl $m=3^t(x+1)^2$ genügt, denn
$$3^{m+R_m-L_m}(x+1)^2\le 3^m m\le 3^m(m+3)\le 3\cdot4^m.$$
Die letzte Ungleichung folgt durch Induktion aus $3(m+4)\le4(m+3)$. Diese Wahl verwendet bereits die unbekannte Trefferzeit $t$.

**Rückrichtung.** Für eine gültige Liste gilt $C^{m+\sum_i a_i}(x)=y_m$ mit der gewöhnlichen Abbildung $C$. Wäre $y_m\ne1$, hätte wegen der Fortsetzung bei 1 auch kein früherer ungerader Wert 1 sein können. Satz 1 widerspricht dem erfolgreichen Test. Für gerade Starts stellt man die anfänglichen Halbierungen voran.

**Reichweite.** In EA.lean beweist EA.equivalence genau diese Äquivalenz. Die lokale Definition prüft die Parität durch den Rest modulo 2 und verwendet eine rekursive Iteration. Sie entspricht der gewöhnlichen Vorschrift inhaltlich. Das Lean-Modul importiert die offizielle Deklaration nicht. Weder die Äquivalenz noch der Zeitwert in der Hinrichtung beweist das universelle Eintreten des Tests.

## 3. Vollständige Klassifikation beschränkter Verzögerung

**Satz 2 (DY–DZ).** Für jedes ganzzahlige $B\ge0$ terminiert der folgende Algorithmus und gibt genau die ungeraden $y\ge3$ mit endlichem $\tau$ und $m_*-\tau\le B$ zurück.

Ein Knoten bezeichnet einen Weg von $x>1$ bis zur ersten 1 mit Länge $j$, Anstiegszahl $R$ und Maximum $L$. Setze
$$c_j=(3/4)^{j+B}/4,\qquad P=2(x-1)3^R c_j,\qquad S=(x+1)^2 3^{R-L}c_j.$$
Ein Treffer ist genau $S\le1$. Erzeuge rückwärts von 1 aus alle Vorgänger $(2^a v-1)/3$ mit positivem $a$, gerade für $v\equiv1$ und ungerade für $v\equiv2$ modulo 3. Für $3\mid v$ gibt es keine. Überspringe die Schleife bei 1. Jeder so erzeugte Vorgänger ist ungerade, der Exponent exakt. Die folgenden Ausschlüsse gelten für den Knoten und sämtliche Erweiterungen.

1. **DY.** Verwirf bei $P/3^L\ge1$. Beim Aneinanderfügen zweier Wörter ist die maximale Länge höchstens die Summe der beiden Maxima. Damit ist $F$ des Gesamtworts mindestens die Summe beider $F$. Satz 1 für den vorangestellten Teil liefert für den Gesamttestwert strikt mehr als $P/3^L$. Das gilt auch bei leerem Teil. Bereits mit dem kleineren $F$ des Elternknotens darf man diesen Ausschluss testen. Für wachsendes $a$ wächst der Vorgänger unbegrenzt, sodass die Schleife pro Knoten endet.
2. **DZ.** Beginnt der Weg mit einem Nichtanstieg und gilt $P\ge1$, so verwerfe bei $S>1$. An dieser Grenze kann kein Anstiegsblock beide Teile schneiden. Hat der vorangestellte Teil ein Maximum $\ell\ge L$, so bleiben im hinteren Teil alle $R$ Anstiege kostenwirksam. Satz 1 für den vorderen Teil liefert einen Gesamttestwert strikt größer als $P$. Ist $\ell<L$, so bleibt das Maximum $L$. Die quadratische Schranke aus Satz 1 über den vorderen Teil zeigt dann, dass der Gesamttestwert mindestens $S$ ist. Insbesondere muss jede erfolgreiche Erweiterung bei $P\ge1$ das Maximum $L$ behalten. Beim Durchlaufen der Exponenten ab $a\ge2$ sind $R,L$ fest, beide Testgrößen wachsen mit dem Vorgänger.

**Abbruchbeweis.** Angenommen, es gäbe einen unendlichen überlebenden Rückwärtspfad. Ab dem ersten Knoten oberhalb von 1 ist $P$ positiv und rückwärts monoton nach der linearen Schranke. Bei $a\ne2$ gewinnt $P$ mindestens den Faktor $9/8$. Tatsächlich ist für einen Vorwärtsschritt $u\to v$ das Verhältnis rückwärts $3^{1+b}(u-1)/(4(v-1))$. Bei $a=1$ setze $2v=3u+1$ und $u\ge3$ ein, bei $a\ge3$ nutze $3u+1\ge8v$.

Es gibt unendlich viele $a\ne2$, denn ein rückwärts unendlicher Zweierabschnitt ab festem $v>1$ erforderte $3^d\mid v-1$ für alle $d$ nach $4^d(v-1)=3^d(u-1)$. Also wächst $P$ unbegrenzt. Es gibt auch unendlich viele Nichtanstiege, da rückwärtige Anstiege positive Zahlen streng verkleinern.

Fixiere nun eine Grenze mit Nichtanstieg und $P\ge1$. An jeder später rückwärts erreichten solchen Grenze muss $S\le1$ gelten, sonst greift DZ. Jede dieser Grenzen ist also selbst eine erfolgreiche Erweiterung der fixierten Grenze. Nach dem Beweis der Regel DZ bleibt $L$ an allen diesen Grenzen gleich und damit durch Monotonie auch dazwischen. Bei festem $L$ nimmt $S$ rückwärts bei Anstiegen denselben Wert an, bei jedem Nichtanstieg wächst es mindestens um den Faktor $27/25$, denn $6(v+1)\le5(u+1)$. Das widerspricht $S\le1$ an unendlich vielen Grenzen. Ein endlich verzweigter unendlicher Baum hätte einen unendlichen Pfad (Lemma von König). Daher ist der Baum endlich. Die Vorgängerformel und die bewiesenen Ausschlüsse liefern die Vollständigkeit. Dieser Abbruchbeweis gilt für die erweiterte Suche. Er setzt die frühere Endlichkeitsaussage DY nicht voraus.

### 3.1 Warum die Schnittstelle zählt

Der DX-Beweis lässt sich direkt aus der Exponentenliste gewinnen. Die Länge der anfänglichen Anstiegsfolge ist bei leerer Liste oder erstem Exponenten ungleich 1 null, sonst eins plus die entsprechende Länge des Restes. Das Maximum ist bei nichtleerer Liste das Maximum dieser Anfangslänge und des Maximums des Restes. EA.extract wählt bei Gleichstand die vordere Möglichkeit und konstruiert die beiden Teilketten. EA.bound benötigt somit keine vorgegebene Blockwahl. EA.boundary zeigt durch Induktion über $p$, dass bei Anfangslänge null von $q$ das Maximum von $p$ und $q$ auch das Maximum der Verkettung ist. EA.safe verbindet beide Argumente mit DZ.split.

**Gegenbeispiel zur Streichung der Bedingung.** Wähle $B=5$. Der Start 7 mit Exponenten $(1,1,2,3,4)$ hat $S\le1$. Nach einem Übergang beginnt bei 11 die Restliste $(1,2,3,4)$ mit $P\ge1$ und $S>1$. Die längste Folge des Gesamtwortes überquert den Schnitt. Ein unbedingter Ausschluss würde also 7 verlieren. Alle drei numerischen Aussagen sind in Lean durch direkte Auswertung geprüft.

### 3.2 Endlichkeit und Vollständigkeit mit nur einer Ausschlussregel (EB)

**Satz 3.** Man kann DY beim Aufbau des Baums weglassen. Für jedes $B\in\mathbb N$ ist die Menge der von der Wurzel $(1,[])$ allein mit DZ erreichbaren Knoten endlich. Sie enthält jedes Paar $(x,w)$ aus einem ungeraden Start und seiner Exponentenliste bis zum ersten Besuch bei 1 mit Testverzögerung höchstens $B$.

**Beweis der endlichen Verzweigung.** Sei $v$ der bisherige Wert, $j$ die Länge seines Restwegs und $u=(2^a v-1)/3$ ein zugelassener Vorgänger. Schreibe $D=4^{j+1+B+1}$. Für $a=1$ gibt es höchstens einen Vorgänger. Für $a\ge2$ muss entweder $2(u-1)3^{j+1+B+R}<D$ oder $(u+1)^2 3^{j+1+B+R-L}\le D$ für die neuen Zähler gelten. In beiden Fällen ist $u\le D+1$. Wegen $v\ge1$ folgt $a\le2^a v=3u+1\le3(D+1)+1$. Diese grobe Schranke dient dem Beweis, nicht als praktische Schleifengrenze.

**Stärkere Aussage über beliebige Rückwärtspfade.** Die Liste am Ausgangspunkt darf sogar ein beliebiges festes Wort sein. Setze für jeden Knoten der Länge $j$ oberhalb von 1
$$D_j=4^{j+B+1},\quad A_j=3^{j+B+R},\quad U_j=A_j(x-1)/D_j,\quad V_j=A_j(x+1)^2/D_j.$$
Es gilt $P=2U_j$ und $S=V_j/3^L$. Auf jedem unendlichen Rückwärtspfad wachsen $U_j,V_j$ gegen unendlich. Aus Abschnitt 3 folgen monotones Wachstum und unendlich viele Faktoren mindestens $26/25$ für jede der beiden Größen, möglicherweise an verschiedenen Stellen. Für $U$ reichen die Exponenten ungleich 2, für $V$ die Exponenten ungleich 1. EB.grows beweist dies mit natürlichen Zahlen durch Kreuzmultiplikation.

Wähle nun eine einzige Grenze mit Nichtanstieg und $P\ge1$. Sei $L_0$ das dortige Maximum. Bei jedem weiter rückwärts gelegenen Knoten mit $S\le1$ müsste nach EA.safe das Maximum weiterhin $L_0$ sein. Ab $V_j\ge3^{L_0}+1$ ist das unmöglich. **Ab einem gewissen Punkt scheitert jeder Test auf diesem Pfad**, auch zwischen zwei Grenzen. Bei der nächsten Nichtanstiegsgrenze schneidet DZ den Pfad ab. Somit existiert kein unendlicher Pfad durch die zugelassenen Knoten.

**Endlichkeit des Baums.** EB.finiteTree beweist die Existenz einer endlichen Liste, die alle erreichbaren Knoten enthält. Hätte ein Knoten keine solche Liste, so müsste wegen der endlichen Verzweigung mindestens ein Kind dieselbe Eigenschaft haben. Wiederholte Auswahl ergäbe den ausgeschlossenen Pfad. EB.complete zeigt per Induktion über den ersten Treffer, dass jede erfolgreiche Liste auf dem ganzen Weg zur Wurzel zugelassen bleibt. EB.finiteHits kombiniert beides. Die Aussage ist eine endliche Überdeckung. Sie gibt weder die konkrete Liste noch eine verifizierte Implementierung aus.

**Überschneidung der Regeln (Papierbeweis).** Bezeichne mit $\ell$ die Länge der anfänglichen Anstiegsfolge eines Restwegs. An jedem mit DZ erreichten Knoten gilt $P<3^\ell$ oder $S\le1$. Das ist an der Wurzel klar und gilt bei einem vorangestellten Nichtanstieg direkt durch DZ. Bei einem vorangestellten Anstieg $u\to v$ steigt $\ell$ um eins, $P$ wächst um den Faktor $9(u-1)/(4(v-1))<3$ und $S$ nimmt nicht zu, weil $2(v+1)=3(u+1)$ und $L$ nicht sinkt. Damit bleibt die Alternative erhalten. Im ersten Fall gilt $P<3^L$, im zweiten folgt dies aus $2(x-1)<(x+1)^2$. Der DY-Ausschluss verwirft also keinen weiteren von DZ zugelassenen Knoten. Die im Programm verwendete schwächere Prüfung mit dem Restanstiegszähler des Elternknotens kann dies ebenfalls nicht. Diese Aussage über identische Knoten ist stärker als die Endlichkeit und separat vom Lean-Beweis zu lesen.

## 4. Prüfergebnisse

| B | Besuchte Knoten einschließlich 1 | Tiefe | Treffer | Größter Start |
|---:|---:|---:|---:|---:|
| 10 | 19 | 8 | 6 | 15 |
| 20 | 159 | 17 | 28 | 225 |
| 30 | 1690 | 26 | 94 | 901 |
| 40 | 18526 | 36 | 357 | 5057 |
| 50 | 201855 | 47 | 1280 | 22785 |
| 60 | 2179952 | 59 | 4644 | 121521 |

Für jede Grenze 0 bis 40 Vergleich mit der DY-Tabelle, zusätzlich bei 10, 20, 30, 40 mit der alten Suche. Bei 60 unabhängige direkte Vorwärtsiteration aller 124999 ungeraden Starts von 3 bis 249999. Der Ausschluss noch größerer Starts folgt aus Satz 2. Die Größen beziehen sich auf die Verzögerung des Tests, nicht auf die gewöhnliche Laufzeit.

Die ergänzende Kontrolle in audit.py prüft 45.057 zulässige Schnitte in allen binären Mustern der Länge bis 12. Dabei steht 2 für jeden Nichtanstieg. Bei den ungeraden Starts von 3 bis 9999 wurden für die jeweils kleinste erfolgreiche Verzögerungsgrenze 280 Schnitte mit Anfangslänge null und $P\ge1$ gefunden. Alle erfüllten die Folgerung von EA.safe. Diese Kontrollen ersetzen keinen Beweis für beliebige Listen.

Die unabhängige Implementierung single.py speichert ganze Exponentenlisten, zählt die Anstiege bei jedem Schritt neu und verwendet ausschließlich DZ. Für $B=0,\ldots,40$ stimmen die Trefferlisten paarweise mit search.py überein. Bei $B=40$ wurden in beiden Varianten 18.526 Knoten einschließlich Wurzel besucht.

## 5. Reichweite der früheren Resultate

Die analytischen Arbeiten bilden einen zweiten Beweisweg. Hier sind ihre Aussagen zusammengeführt, soweit für die Abhängigkeiten nötig. Ihre vollständige Nachprüfung bleibt offen. Keine davon ist Voraussetzung für Satz 2.

- DR und DS untersuchen die Gesamtlänge der längsten Blöcke. Für festes $y$ beansprucht DR für jede feste Blockzahl asymptotisch höchstens $\mu/\alpha$ Anteil. DS erweitert dies auf $k=o(\ln\ln m)$ mit Ausnahmen unter den dyadischen Größenbereichen. Das Entfernen der Ausnahmen ist durch DS allein nicht gerechtfertigt.
- DT verfeinert die Behandlung der Lücken zwischen markierten Blöcken. Bei keinem Abstieg unter $y$ und fester Blockzahl sollen für große $m$ mehr als $0{,}2618m$ Anstiege außerhalb bleiben. Ein solcher unterer Wert erzwingt keinen Erfolg des Tests.
- DU lokalisiert bei durchgehend $y_i\ge y$ und $m\ge100000(\lfloor\log_2 y\rfloor+1)$ für $F_m/m\le0{,}262$ das Blockende zwischen $0{,}414m$ und $0{,}416m$. Die Schwelle $0{,}262$ liegt oberhalb von $\delta/\alpha$.
- DV und DW geben für $y\ge65536$ Gültigkeitsgrenzen eines bedingten Abstiegs bei $F_m/m\le\delta/\alpha$. DV verwendet einen logarithmischen Zuschlag, DW den quantitativen Teilraumsatz von [Evertse und Ferretti, Korollar 1.3](https://annals.math.princeton.edu/wp-content/uploads/annals-v177-n2-p04-p.pdf#page=5). Die Übertragung der Höhenbedingungen und die Zählung disjunkter Fenster sind gesondert zu prüfen. DX ersetzt in seinem analytischen Teil die Voraussetzung des fehlenden Abstiegs durch das Ausbleiben der 1. Die Schwellen dürfen dabei nicht ungeprüft übernommen werden.

Die [Archivquellen](https://github.com/ipt01titus/open-math-agents/tree/1d7a13e555b046faa3f376e6651f725acf1da817/research/collatz/archive-iii-20261223/Notizen) tragen die Kennungen DR 3028386, DS 3029810, DT 3031611, DU 3034072, DV 3036072, DW 3038008 und DX 3040310. [DY](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=3040562) ergänzt die inverse Suche. Rückwärtsbäume und Zertifikate für Laufzeiten finden sich bereits bei [Applegate und Lagarias](https://arxiv.org/abs/math/0103054). Hier betrachten wir die Differenz zwischen Zertifikatszeit und erster 1. Eine Prioritätsaussage über die Literatur ist damit nicht verbunden.

## 6. Offene Projektfrage und formaler Status

Im [offenen Teilschritt R1.H1.R2.H2.R1.H2](https://wiki.lefttosolve.com/api/frontier/CollatzConjecture.collatz_conjecture) soll für bestimmte Restklassen der Anteil ungerader Eingaben der verkürzten Abbildung $T$ in einem positiven Präfix höchstens $17/27$ sein. Dabei ersetzt $T$ den ungeraden Schritt durch $(3n+1)/2$. Nach $m$ vollständigen ungeraden Übergängen wurden $j=2m-R_m+X_m$ Schritte von $T$ und genau $m$ ungerade Eingaben gezählt. Das Ziel lautet dann $17R_m\le7m+17X_m$. Innerhalb eines Übergangs steht die ungerade Eingabe zuerst, sodass man einen erfolgreichen Zeitpunkt bis zum Ende des Übergangs verlängern kann.

Ein einheitlicher konstanter Suchhorizont scheitert bereits für $n=2^{6k+1}-1$, $k\ge2$. Es gilt $n\equiv1023\bmod1024$ und $n\equiv1\bmod9$. Für $0\le i<6k+1$ ist $T^i(n)=3^i2^{6k+1-i}-1$ ungerade. Das widerlegt keine startabhängige Frist. Die Klassifikation aus Satz 2 erfasst nur Bahnen mit Treffer. Es fehlt eine Garantie für beliebige Starts.

**Gegenprüfung am offiziellen Teilschritt.** Leaf.cylinder zeigt, dass die ersten $k$ Paritäten für $n$ und $n+2^k q$ dieselbe Zahl ungerader Eingaben liefern. Leaf.family bestätigt für $1535+65536q$ bei $j=16$ die Schranke mit 10 ungeraden Eingaben. Die Klasse 1535 kommt schon in [Projektdeklaration 837702](https://wiki.lefttosolve.com/api/decl/837702) vor. Ein Neuheitsanspruch wäre unbegründet. Für die 64 Ausgangsreste modulo 1024 aus dem untersuchten Teilschritt liefert leaf.py bis Schritt 20 für 38.208 von 65.536 binären Verfeinerungen einen Zeugen. Es wurden alle binären Verfeinerungen gezählt, ohne Gewichtung nach der weiteren Bedingung modulo 9 bzw. 27. Dieser Anteil beschreibt nur das endliche Experiment. Die übrigen Klassen sind damit nicht widerlegt. Die Lean-Datei arbeitet mit rekursiver Zählung und liefert keine Einreichung für die offizielle Aussage mit Finset.

### 6.1 Exakte Zählung für den Dichteschritt (EC)

Der Dichteschritt verwendet die verkürzte Abbildung $T$, die Zeit $j$ zählt also einzelne Eingaben dieser Abbildung. Schreibe $O_j$ für die Zahl ungerader Eingaben und $s_j=27O_j-17j$. Ein Zeuge liegt vor, sobald $s_j\le0$ für ein $j\ge1$. Wir nennen einen Start bis Tiefe $k$ offen, wenn $s_j>0$ für alle $1\le j\le k$. Das betrifft nur diesen Test. Ein Zeuge ist kein Beweis eines Besuchs bei 1.

**Satz 4.** Für alle $x\ge0$, ungeraden $d\ge1$ und $k\ge0$ sind unter $x+di$, $0\le i<2^k$, genau $F(k,0)$ Starts bis Tiefe $k$ offen. Hier ist $F(k,s)$ eine Zählfunktion mit zwei Argumenten, getrennt von der Restanstiegszahl $F_m$ in Abschnitt 1. Es gilt für $s\ge0$
$$F(0,s)=1,\qquad F(k+1,s)=F(k,s+10)+[s>17]F(k,s-17).$$
Der zweite Summand wird bei $s\le17$ als null gelesen. Weiter gilt
$$F(21t,0)\le2^{20t}\qquad(t\in\mathbb N).$$

**Beweis.** Teile den Index nach gerader und ungerader Parität. Da $d$ ungerade ist, besteht eine Hälfte der Ausgangszahlen aus geraden, die andere aus ungeraden Zahlen. Nach einem Schritt haben die Hälften Schrittweiten $d$ und $3d$, beide wieder ungerade. Der Zähler verändert sich um $-17$ oder $+10$. Gleichheit mit null beendet den Test bereits. Induktion über die Zahl der Schritte gibt die Rekursion. Dieser Beweis verwendet die klassische Paritätskodierung von Terras und Everett, siehe [Lagarias, The 3x+1 Problem and Its Generalizations, Abschnitt 2](https://web.williams.edu/Mathematics/sjmiller/public_html/310Fa25/addcomments/Lagarias_3x%2B1AndItsGeneralizations.pdf#page=5). Die Spezialisierung und formale Kontrolle werden hier ohne Anspruch auf mathematische Priorität dokumentiert.

Setze $A=51^{27}+50^{27}$ und $D=51^{17}50^{10}$. Die Rekursion liefert durch Induktion
$$F(k,s)D^k50^s\le A^k51^s.$$
Denn die beiden Beiträge im Induktionsschritt sind nach Herausziehen von $A^k51^s$ durch $51^{27}$ und $50^{27}$ begrenzt. Weglassen eines Zweigs kann die Summe nur verringern. Da $A^{21}\le 2^{20}D^{21}$, folgt die Schranke. Insbesondere geht der offene Anteil gleichmäßig über alle ungeraden Schrittweiten und Anfangspunkte gegen null. Eine einzelne nicht erfasste Zahl wäre damit vereinbar.

### 6.2 Was der Filter modulo 27 ändert

Die 64 im Projekt genannten binären Reste sind exakt alle bis Tiefe 10 offenen Reste modulo 1024. Ihre Zählerstände 19, 46, 73 und 100 treten 30-, 25-, 8- und einmal auf. Für jede feste Klasse modulo 27 und Tiefe $k\ge10$ ist deshalb die Zahl offener Klassen modulo $27\cdot2^k$ innerhalb dieser Auswahl
$$30 F(k-10,19)+25 F(k-10,46)+8 F(k-10,73)+F(k-10,100)=F(k,0).$$
Für jeden Anfangsrest $r$ wählt man $b$ so, dass $r+1024b$ den gewünschten Rest modulo 27 hat. Dann variiert man $r+1024(b+27i)$. Nach zehn Schritten ist die Schrittweite $27\cdot3^{O_{10}}$ ungerade, sodass die Fortsetzungen nach Satz 4 gezählt werden. Die Untergrenze $n\ge1000$ ändert keine Restklasse, da man Vertreter um volle Perioden erhöhen kann. Alle zehn zulässigen Klassen modulo 27 besitzen daher dieselbe Quote. Das gilt für vollständige Perioden, nicht zwangsläufig für beliebig abgeschnittene Intervalle.

| Tiefe | Offener Anteil unter den 64 Ausgangsklassen |
|---:|---:|
| 10 | 100 % |
| 20 | 41,69921875 % |
| 64 | 2,413632 % |
| 128 | 0,122157 % |
| 256 | 0,00059416 % |
| 512 | $3{,}815\cdot10^{-8}$ % |
| 1024 | $3{,}913\cdot10^{-16}$ % |

Die Zahlen sind Anteile in vollständigen Restklassensystemen. Sie messen keinen Anteil am Gesamtbeweis. Die Nebenvoraussetzung modulo 27 kann für Argumente über Vorgänger oder andere Bahnen wichtig sein. Als Filter für endliche Paritätswörter des Starts allein verbessert sie die Quote nicht.

### 6.3 Unabhängige Kontrolle und mittlere Zeit

In check.py wird die Vorwärtsrekursion durch eine zweite Zählung geprüft. Beim ersten Erfolg in Schritt $j$ muss die Zahl der ungeraden Eingaben genau $q_j=\lfloor17j/27\rfloor$ sein, da der letzte Schritt den Zähler um 17 senkt. Aus allen Wörtern mit $q_j$ Einsen entfernt man die Fortsetzungen früherer Erfolge. Für deren Anzahl $f_j$ zum ersten Erfolgszeitpunkt ergibt sich
$$ f_j=\binom{j}{q_j}-\sum_{i=1}^{j-1}f_i\binom{j-i}{q_j-q_i}.$$
Die Zahl offener Wörter verdoppelt sich im nächsten Schritt abzüglich $f_j$. Beide Rechnungen stimmen für jede Tiefe bis 1024 überein. Für die Tiefen 10, 16 und 20 wurden zusätzlich alle zulässigen ternären Klassen direkt gezählt. In density.csv sind Zähler und Nenner exakt, die letzte Spalte ist gerundet.

Der Grenzverteilung der ersten Zeugenzeit $J$ auf den 64 Ausgangsklassen entsprechen nach den ersten zehn Schritten faire unabhängige Paritätsbits. Dies folgt für jedes endliche Präfix aus der fortgesetzten Halbierung in Satz 4. Die mittlere Änderung des Zählers ist $-7/2$. Bei Erfolg liegt der Endstand zwischen $-16$ und 0. Aus einem positiven Stand $s$ beträgt die erwartete Restzeit daher mindestens $2s/7$ und höchstens $2(s+16)/7$. Zum Beweis summiert man die erwarteten Änderungen bis zum früheren von Erfolg und einer festen Grenze $N$. Der erwartete Restbeitrag auf den noch offenen Pfaden verschwindet für $N\to\infty$, weil der Zähler dort höchstens $s+10N$ beträgt und die offene Wahrscheinlichkeit nach der Gewichtsschranke exponentiell fällt.

Die Summe der offenen Wahrscheinlichkeiten bis einschließlich Tiefe 1023 plus die gewichteten Restzeiten der bei 1024 noch offenen Pfade liefert mit rationaler Rechnung
$$22{,}93510519969806406<\mathbb E[J]<22{,}93510519969806409.$$
Dieses Intervall betrifft die Verteilung der endlichen Präfixe. Es ist weder eine individuelle Frist noch ein Nachweis, dass der ungekürzte Durchschnitt über die positiven ganzen Zahlen existiert.

### 6.4 Übertragung auf kleinere Startwerte (ED)

Die Zusatzbedingungen modulo 27 allein ändern nach Satz 4 die Häufigkeit eines festen Paritätspräfixes nicht. Nun vergleichen wir zwei verschiedene Bahnen. Dabei verwenden wir weiterhin $T$ und $s_j$ aus Abschnitt 6.1. Sei $W(n)$ die Existenz eines $j\ge1$ mit $s_j(n)\le0$ und $B(n)$ die Negation von $W(n)$. Der Buchstabe $B$ mit Argument bezeichnet hier ein Prädikat, die Verzögerungsgrenze aus Abschnitt 3 bleibt davon unabhängig. Der Bereich $H$ ist der in Abschnitt 6 beschriebene [offizielle Teilschritt](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/CollatzConjecture.collatz_conjecture.R1.H1.R2.H2.R1.lean) mit $n\ge1000$, den 64 Resten modulo 1024 und
$$n\bmod9\in\{1,5,7\}\quad\text{oder}\quad n\bmod27=4.$$

**Satz 5.** Für jedes feste $D\ge0$ sind folgende zwei Aussagen äquivalent.

1. Alle $n\in H$ erfüllen $W(n)$.
2. Alle $n\in H$, die nach den nachstehenden Ausschlüssen übrig bleiben, erfüllen $W(n)$.

Die Ausschlüsse sind jeweils hinreichend, um eine Zahl als kleinstes zu 3 teilerfremdes Gegenbeispiel zu verwerfen. Ein individueller Nachweis von $W(n)$ folgt daraus zunächst nicht.

- Verwirf $n\bmod243\in\{10,91\}$.
- Verwirf $n\bmod9=5$, wenn die erste gerade Eingabe der $T$-Bahn durch vier teilbar ist.
- Für $1\le l\le D$ und $0\le m<2^l$ setze $c=O_l(m)$, $v=T^l(m)$, $M=3^c$. Verlange stets $s_i(m)>0$ für $1\le i\le l$, $m<v<M$ und $2^l<M$. Verwirf $n=v+Mk$ mit $k\ge0$, wenn $3\nmid m+2^lk$.

**Beweis.** Angenommen, ein Gegenbeispiel in $H$ existiert. Wähle das kleinste $n$ unter sämtlichen zu 3 teilerfremden positiven Zahlen mit $B(n)$. Dass dieses Minimum in $H$ liegt, muss erst bewiesen werden. Für $1\le n<1000$ findet sich stets ein Zeuge bis Schritt 81 (ED.tiny). Die ersten zehn Schritte erzwingen nach EC.classes die binäre Bedingung. Für die ternäre Bedingung verwenden wir folgenden Grundsatz. Gelangt eine kleinere zu 3 teilerfremde Zahl auf einem Weg mit durchweg positiven nichtleeren Präfixsummen zu $n$, so setzt sich der Weg mit den positiven Summen von $n$ fort. Die kleinere Zahl widerspricht dann der Minimalität.

| Eingang $n$ | Kleinerer Start | Paritätswort bis $n$ | Stand am Ende |
|---|---|---|---:|
| $3k+2$ | $2k+1$ | 1 | 10 |
| $9k+4$ | $8k+3$ | 110 | 3 |
| $81k+10$ | $64k+7$ | 111010 | 6 |

In der ersten Zeile entgeht $n$ dem Widerspruch nur für $n\bmod9=5$, in der zweiten nur für $n\bmod27=4$. Damit liegt das Minimum in $H$. Die dritte Zeile schließt zusätzlich genau die beiden angegebenen Reste modulo 243 aus. Die Wörter lesen sich in zeitlicher Reihenfolge, mit 1 für eine ungerade Eingabe.

**Treffen nach einer Anfangsfolge.** Ist $n\bmod9=5$, setze $m=(n-2)/3$. Dann ist $m$ kleiner und $m\bmod3=1$. Für die beiden aktuellen Werte bleibt die Beziehung $x=3y+2$ während gemeinsamer ungerader Schritte erhalten. Eine erste gerade Eingabe tritt ein, denn nach $r$ ungeraden Schritten muss $2^r$ den festen Wert $n+1$ teilen. Wenn $x=4u$, dann ist $y\equiv2\bmod4$. Die größere Bahn läuft über $2u$ nach $u$, die kleinere über $y/2$ ebenfalls nach $u$. Die letzten beiden Zeichen lauten 00 und 01. Zuvor sind alle Zeichen gleich. Die erste Halbierung senkt beide Zähler um 17. Am Treffpunkt hat die kleinere Bahn einen um 27 höheren Stand und behält diesen Vorsprung. Damit würde sie ebenfalls $B(m)$ erfüllen. ED.meet formalisiert diese Übertragung mit beliebigem Anfangsstand.

**Allgemeine Vorgänger.** Die ersten $l$ Paritäten von $m+2^lk$ stimmen mit denen von $m$ überein. Nach $l$ Schritten ist der Wert $v+3^ck$ (ED.affine). Die Bedingungen stellen sicher, dass der neue Startwert kleiner als $n$ ist und alle Präfixsummen positiv bleiben. Also kann das Minimum auch den dritten Ausschluss nicht erfüllen. Damit folgt die erste Aussage aus der zweiten. Die umgekehrte Richtung ist Einschränkung des Definitionsbereichs.

ED.reduce ist eine lokale Lean-Äquivalenz für den rekursiven Zähler. Die Übereinstimmung mit der Finset-Formulierung folgt inhaltlich aus der Summation der Paritäten. Eine Übersetzung in das offizielle Projektmodul steht aus. Das klassische Sieben über kleinere Vorgänger beschreibt bereits [Barina 2025, Abschnitt 3.2](https://doi.org/10.1007/s11227-025-07337-0). Hier sind zusätzlich die strikten Präfixbedingungen und die Teilerfremdheit für das Dichteproblem wesentlich. Eine allgemeine Prioritätsaussage wird nicht erhoben.

### 6.5 Vergleich der Ausschlüsse und Grenze des Verfahrens

Die Bezugsgröße ist die natürliche Dichte innerhalb von $H$, also der Grenzwert relativer Anzahlen in Anfangsintervallen. Sie unterscheidet sich von den offenen Anteilen nach $k$ Schritten aus Abschnitt 6.2. Die Tabelle berücksichtigt in jeder Zeile auch die Treffregel.

| Maximale Vorgängerlänge $D$ | Verwendete Wörter nach Entfernen von Überdeckungen | Disjunkte ternäre Restklassen | Ausgeschlossener Anteil von $H$ |
|---:|---:|---:|---:|
| 6 | 1 | 2 | 8,316 % |
| 9 | 4 | 8 | 9,007 % |
| 11 | 18 | 36 | 10,092 % |
| 14 | 70 | 140 | 10,540 % |
| 18 | 309 | 618 | 10,768 % |

**Rechnung.** Sei $r$ die Anzahl der anfänglichen ungeraden Schritte. Bei $n+1=2^r h$ mit ungeradem $h$ ist die erste gerade Eingabe $3^r h-1$. Unter den 64 binären Resten erzwingen zwölf bei $r\le8$ die Teilbarkeit durch vier. Für 511 gilt $r=9$, für 1023 gilt $r\ge10$. In der ersten Klasse und bei jedem festen $r$ der zweiten Klasse sind die beiden ungeraden Reste von $h$ modulo vier gleich häufig. Die Restsumme der Klassen mit $r$ größer als eine wachsende Grenze geht geometrisch gegen null. Die binäre Quote ist also $(12+1/2+1/2)/64=13/64$.

Die ternären Klassen der Vorgänger haben bei $D=18$ zusammen den relativen Anteil $4757/98415$ in $H$. Davon entfallen $257/32805$ auf $n\bmod9=5$. Die Treffregel wirkt nur auf diesen Rest, der vor dem Sieben einen Anteil von $3/10$ hat. Der chinesische Restsatz liefert nach Abzug der Überlappung
$$\frac{4757}{98415}+\left(\frac3{10}-\frac{257}{32805}\right)\frac{13}{64}
=\frac{1356487}{12597120}.$$
Die beiden unabhängigen Rechnungen in sieve.py und edcheck.py erzeugen einerseits zulässige Paritätswörter samt affinen Konstanten, andererseits alle ungeraden Eingänge unter $2^l$ durch direkte Iteration. Sie vergleichen die disjunkten Restklassen, nicht nur deren Anzahl. edrules.csv enthält die 618 Klassen. Die Dichteberechnung ist nicht in Lean formalisiert.

**Offene Lücke.** Für jedes feste $D$ und jedes $h\ge10$ wähle per chinesischem Restsatz $n\ge1000$ mit $n\equiv-1\bmod2^h$ und $n\equiv1\bmod3^{D+5}$. Diese Zahlen gehören zu $H$. Die erste Ausschlussregel greift nicht, und die Treffregel benötigt den Rest 5 modulo 9. Ein zulässiger Vorgänger der Länge höchstens $D$ müsste $v=1$ haben, weil $v<3^c$ und $c\le D$. Das ist wegen $m<v$ und $T^l(0)=0$ unmöglich. Die ersten $h$ Eingaben sind ungerade. Somit bleibt für jedes feste $D$ die Wartezeit bis zu einem möglichen Dichtezeugen unbeschränkt über die verbleibenden Starts. Diese Aussage liefert kein Gegenbeispiel für einen einzelnen Start.

### 6.6 Wie früh kann eine kleinere Bahn die übrigen Starts treffen? (EE)

**Satz 6.** Seien $1\le m<n$, $3^h\mid n-1$ und die ersten $j$ Eingaben der verkürzten Abbildung $T$ ab $n$ ungerade. Angenommen, $T^k(m)=T^j(n)$. Schreibe $c=O_k(m)$ für die Zahl ungerader Eingaben auf dem Weg von $m$. Dann gilt
$$c\ge j+h+1.$$
Für $h\ge1$ gilt zusätzlich
$$ k\ge j+h+2,\qquad k+c-2j\ge2h+3.$$
Der letzte Ausdruck misst den Zeitversatz in gewöhnlichen Collatz-Schritten an diesen beiden Endpunkten. Der Satz schließt $j=0$ ein, gilt also auch für beliebig lange Vorgängerwege direkt zu $n$. Keine Dichteannahme wird benötigt.

**Beweis.** Mit $d=O_i(x)$ gilt die doppelte Abschätzung
$$3^d x\le 2^i T^i(x),\qquad 2^i(T^i(x)+1)\le3^d x+3^i.$$
Die erste Ungleichung entsteht durch Weglassen der positiven Summanden. Für die zweite ist der additive Term in $2^iT^i(x)$ höchstens $3^i-2^i$. Dies folgt induktiv, weil beim Anhängen eines ungeraden Schritts der bisherige Term verdreifacht und $2^i$ addiert wird und bei einem geraden Schritt der Term unverändert bleibt. Bei lauter ungeraden Eingaben herrscht in der zweiten Schranke Gleichheit. Daher muss $k>j$ gelten. Andernfalls wäre $(3/2)^k(m+1)<(3/2)^j(n+1)$ und damit kein Treffen möglich.

Schreibe $l=k-j$, $v=T^l(m)$, $p=O_l(m)$, $d=O_j(v)$ und $M=3^{j-d}$. Es gilt $c=p+d$. Vergleiche die letzten $j$ Schritte ab $v$ mit denen ab $n$. Wegen $2^j(T^j(n)+1)=3^j(n+1)$ ergeben die beiden Schranken
$$Mn\le v<M(n+1). \tag{6}$$

Angenommen, $c\le h+j$. Dann ist $p\le h+j-d$, also $M(n-1)=3^p t$ für ein ganzzahliges $t\ge0$. Wir verwenden die folgende Rückrechnung. Ist $T^l(m)>3^p t$, dann existiert ein $a\ge1$ mit
$$m=a+2^l t,\qquad T^l(m)=T^l(a)+3^p t.$$
Für $l=0$ ist das unmittelbar. Beim ersten geraden Schritt wendet man die Induktionsannahme auf $T(m)$ mit demselben $t$ an und verdoppelt den ermittelten Start. Beim ersten ungeraden Schritt verwendet man $3t$. Ist dann $T(m)=b+2^{l-1}3t$ mit $b\ge1$, so ist $a=(2b-1)/3$ eine positive ganze Zahl, da $2T(m)=3m+1$. Beide Fälle liefern die behaupteten Identitäten.

Nach (6) gilt somit $M\le T^l(a)<2M$. Die ersten $l$ Paritäten von $a$ und $m$ stimmen überein. Für $a\ge2$ folgt
$$2\cdot3^p\le 3^p a\le2^l T^l(a)<2^{l+1}M.$$
Für $a=1$ liegt $T^l(1)$ in $\{1,2\}$ und wegen $T^l(1)<2M$ gilt $T^l(1)\le M$. In beiden Fällen ist $3^p\le2^l M$. Multiplikation mit $t$ ergibt $n-1\le2^lt$ und damit $m\ge n$, ein Widerspruch.

Falls $h\ge1$, können nicht alle $k$ Eingaben ab $m$ ungerade sein. Sonst wäre $3^{k-j}(m+1)=2^{k-j}(n+1)$ und somit $3\mid n+1$, unvereinbar mit $3\mid n-1$. Also ist $k\ge c+1$. Das beweist beide Zeitgrenzen. **Lean 4.19** prüft diese Argumente in EE.bounds, EE.pull, EE.window, EE.compare, EE.obstruction und EE.extra.

**Schärfe bei $h=1$.** Für $n=9q+4$ und $m=8q+3$ führt das Wort 110 in drei Schritten von $m$ zu $n$. Hängt man die ersten $j$ ungeraden Schritte von $n$ an, so ist $k=j+3$, $c=j+2$ und der gewöhnliche Versatz genau 5. Für beliebig große $j$ kann man durch den chinesischen Restsatz zugleich $2^j\mid n+1$ erreichen.

**Verschärfung auf Papier.** Bei $h\ge2$ enthält die kleinere Bahn mindestens zwei gerade Eingaben. Kürze gemeinsame letzte ungerade Schritte, was wegen der Injektivität des ungeraden Zweigs möglich ist. Mehr als $j$ abschließende ungerade Schritte sind ausgeschlossen, weil $n\equiv1\bmod3$ kein Bild dieses Zweigs ist. Angenommen, es gebe nur eine gerade Eingabe. Bleibt auf der größeren Bahn mindestens ein Schritt übrig, so ist ihr verbleibender Endwert $z\equiv2\bmod3$. Der Vorgänger $2z$ auf der kleineren Bahn müsste dann das Bild eines ungeraden Schrittes sein, obwohl $2z\equiv1\bmod3$. Es geht tatsächlich ein ungerader Schritt voraus, weil $c>j$. Bleibt auf der größeren Bahn kein Schritt übrig, so endet der anfängliche ungerade Block des Partners bei $2n$. Seine Länge ist höchstens $v_3(2n+1)=1$ für $n\equiv1\bmod9$, im Widerspruch zu $c-j\ge h+1$. Damit sind $k\ge j+h+3$ und der gewöhnliche Versatz mindestens $2h+4$.

### 6.7 Anwendung auf die Restfamilie und unabhängige Kontrolle

Für $r\ge10$, $h\ge2$ gibt es beliebig große $n$ mit $n\equiv-1\bmod2^r$ und $n\equiv1\bmod3^h$. Diese Starts liegen ab 1000 im Bereich $H$. Für $h\ge D+5$ passieren sie die Filter aus Abschnitt 6.5. Satz 6 zeigt, dass auch eine Suche bis zum Ende der ersten $r$ verkürzten Schritte mit höchstens $h$ zusätzlichen ungeraden Eingaben keine kleinere Partnerbahn finden kann. Dies erklärt eine Grenze von Übertragungen auf kleinere Starts. Es schließt weder einen späteren Treffpunkt noch einen späteren Dichtezeugen aus.

**Beispiel.** Für $n=12\,164\,095$ gilt $v_2(n+1)=v_3(n-1)=10$. Ist $T^k(m)=T^{10}(n)$ mit $m<n$, so braucht die Partnerbahn mindestens 21 ungerade Eingaben. Lean liefert mindestens 22 verkürzte Schritte, der zusätzliche Papierbeweis mindestens 23.

Die Zählung gilt auch für das ganze gewöhnliche Zeitfenster von 0 bis $2r$. Bei gerader Zeit $2j$ endet die größere Bahn an $T^j(n)$. Für $j>0$ ist dieser Wert 2 modulo 3 und kann daher kein bei der Verkürzung übersprungener Wert $3u+1$ sein. Bei $j=0$ ist $n$ ungerade. Bei einem Treffen zur ungeraden Zeit $2j+1$ gehe auf beiden Bahnen noch einen Schritt weiter. Der Zeitversatz bleibt gleich und die größere Bahn landet bei $T^{j+1}(n)$. Diese Übertragung auf alle Zwischenzeiten ist ein Papierargument.

**Abgleich.** Die [frühere Untersuchung zum Zeitversatz](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=2938733) betrifft $3^h\mid n$. Hier steht $3^h\mid n-1$, was mit der Bedingung des offiziellen Dichteschritts vereinbar ist. Die affine Abschätzung überschneidet sich mit der [früheren Fensteranalyse](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=2892884). Der entscheidende Schritt in Satz 6 ist die Rückrechnung auf den positiven Hilfsstart $a$. Eine umfassende Neuheitsprüfung steht aus.

eecheck.py berechnet für alle $2\le n\le65535$ und alle $0\le j\le v_2(n+1)$ die Endpunkte. Für alle kleineren positiven Starts werden bis einschließlich Schritt 80 die Minima von $k$, $c$ und $k+c$ getrennt geführt. Von 131.068 Paaren $(n,j)$ hatten 62.280 einen Treffer innerhalb dieses Vergleichsfensters. Alle drei Lean-Schranken bestanden die Kontrolle. Die beiden stärkeren Zeitschranken wurden für $h\ge2$ ebenfalls getestet. Bei $h=1$ wurden alle drei scharfen Grenzen erreicht.

### 6.8 Treffen nach der ersten geraden Eingabe (EF)

In Satz 6 endet das Zeitfenster unmittelbar vor der Verarbeitung der ersten geraden Eingabe. Schon zwei verkürzte Schritte später kann eine wesentlich kürzere Partnerbahn den gleichen Wert erreichen. Dazu muss die erste gerade Eingabe durch vier teilbar sein. Wir schreiben 1 für eine ungerade und 0 für eine gerade Eingabe von $T$.

**Satz 7.** Angenommen, $n$ ist die kleinste zu 3 teilerfremde positive Zahl mit $B(n)$. Für keinen Zeitpunkt $i\ge0$ mit $s_i(n)\le7$ beginnt die Bahn von $x=T^i(n)$ mit dem Wort $1^r00$ für ein $r\ge4$. Hier ist $s_0=0$. Daher bleibt Satz 5 für jedes $D$ richtig, wenn man zusätzlich alle Starts mit einem solchen Vorkommen ausschließt.

**Beweis.** Setze $m=(3x-1)/4$. Wegen $x=4a+3$ ist $m=3a+2$ positiv und teilerfremd zu 3. Es gilt $T^2(x)=3m+2$. Solange $v$ ungerade ist, gilt $T(3v+2)=3T(v)+2$. Die Paritäten von $3v+2$ und $v$ stimmen überein. Somit gilt nach $r-2$ weiteren Schritten
$$z=T^r(x)=3v+2,\qquad v=T^{r-2}(m).$$
Da $4\mid z$, ist $v\equiv2\bmod4$, also $T^2(v)=(3v+2)/4=z/4$. Damit ist
$$T^{r+2}(x)=T^r(m).$$
Die kleinere Bahn hat das Wort $1^{r-2}01$. Der kritischste Stand nach ihrer ersten geraden Eingabe ist $10(r-2)-17\ge3$. Am Treffpunkt vergleicht man
$$s_r(m)=10r-27,\qquad s_{i+r+2}(n)=s_i(n)+10r-34.$$
Der Vorsprung beträgt $7-s_i(n)\ge0$. Alle nichtleeren Präfixe ab $m$ haben also positiven Stand, auch nach dem Treffen. Folglich gilt $B(m)$.

Es bleibt $m<n$ zu zeigen. Für $i>0$ genügt $m<x$ dafür nicht. Nach Satz 5 gilt $n\ge1000$. Mit $q=1501/1000$ gilt für alle $i$ unter der Annahme $B(n)$ die Schranke
$$\big(T^i(n)\big)^{10}\le q^{s_i(n)}n^{10}.$$
Zu Beginn gilt Gleichheit. Für ungerades $x$ ist $T(x)\le q\max(x,n)$, denn $\max(x,n)\ge1000$. Auch $\max(x,n)$ erfüllt die bisherige Schranke, weil $s_i\ge0$. Der Stand steigt um zehn. Bei geradem $x$ fällt er um 17 und die Behauptung folgt aus $q^{17}\le 2^{10}$. Da $3^{10}q^7<4^{10}$, folgt für $s_i\le7$ nun $3x<4n$. Das widerspricht der Minimalität über $m<n$. Zusammen mit dem Minimumargument aus Satz 5 ergibt sich die Äquivalenz. $\square$

**Formaler Umfang.** EF.meeting prüft die Gleichheit der Iterierten ab zwei ungeraden Eingaben bei anschließendem ersten geraden Wert in $4\mathbb N$. EF.shortcut überträgt das Scheitern des Dichtetests ab vier ungeraden Eingaben. EF.control und EF.smaller prüfen die Größenabschätzung mit ganzen Zahlen. EF.restrict und EF.reduce verbinden sie mit der Minimalität und den Filtern aus ED. Die Bedingung $x\bmod16=15$ sichert vier ungerade Eingaben. ED.sync sucht bis zu einer variablen Tiefe die erste gerade Eingabe und testet ihre Teilbarkeit durch vier. Die genaue Übersetzung in Paritätswörter ist hier ein Papierargument.

**Folge für die Familie aus Abschnitt 6.7.** Für $i=0$ sind es $2r+2$ gewöhnliche Schritte ab $n$ und $2r-1$ ab $m$. Bei festem exaktem $r=v_2(n+1)\ge10$ und $n\equiv1\bmod3^h$ greift die Regel bei genau der Hälfte dieser Zahlen im Sinne natürlicher Dichte. Für $w=(n+1)/2^r$ ist $z=3^r w-1$. Genau eine der beiden ungeraden Klassen von $w$ modulo vier hat $3^r w\equiv1\bmod4$, unabhängig von der ternären Bedingung. Zum Beispiel gilt
$$T^{12}(133\,096\,447)=T^{10}(99\,822\,335)=1\,918\,752\,968.$$
Hier ist $r=10$ und $3^{10}\mid n-1$. Satz 6 beschränkt Treffen bis Zeit 10 auf der größeren Bahn und verträgt sich damit.

Für $3^r w\equiv3\bmod4$ beginnt das Wort hingegen mit $1^r01$. Das frühere Beispiel $12\,164\,095$ gehört dazu. Bei $h\ge D+5$ bleiben solche Starts nach Abschnitt 6.5 möglich, und für $1\le i\le r$ gilt $s_i=10i>7$. Für kein festes Zeitfenster erzwingen diese Filter deshalb bei allen Starts einen Zeugen oder den Beginn eines Treffers aus Satz 7. Das Verhalten nach dem Fenster bleibt offen.

### 6.9 Welchen Teil von $H$ erfasst die Übertragung?

Wir zählen einen Treffer nur, wenn er vor dem ersten Zeugen für $W(n)$ abgeschlossen ist. Damit zählen wir keine späteren Treffer auf bereits erledigten Bahnen. Es geht um den Anteil in $H$, der durch die ausgewählten Regeln als Ort des kleinsten zu 3 teilerfremden Gegenbeispiels ausscheidet. Andere Begründungen für den Ausschluss, insbesondere ein direkter Zeuge für $W(n)$, bleiben in dieser Quote unberücksichtigt.

Bei $i=0$ umfasst Satz 7 die bisherige Treffregel aus Satz 5 vollständig. Für $r<4$ und das Wort $1^r00$ wäre $s_{r+2}\le0$ bereits vor Schritt 10, was in $H$ unmöglich ist. Der binäre Anteil ist somit $13/64$ nach Abschnitt 6.5, diesmal für jede zulässige ternäre Klasse. Sei $f=4757/98415$ der Anteil des ternären Siebs mit $D=18$ einschließlich der beiden Ausnahmen modulo 243. Für einen binären Trefferanteil $b$ ergibt sich nach dem chinesischen Restsatz $f+(1-f)b$. Bei alleiniger Betrachtung des Beginns folgt $253667/1049760$, also rund $24{,}16\,\%$.

Für spätere Zeitpunkte zählen wir disjunkt nach dem ersten abgeschlossenen Treffer. Bis Tiefe zehn bleiben nur Wörter mit sämtlichen nichtleeren Präfixständen positiv, auch nach einem frühen Treffer. Danach stoppen wir beim ersten Treffer oder beim ersten nichtpositiven Stand. Für die Zählung genügt neben dem Stand ein Merkmal für einen möglichen Anfang des Musters. Nach einem Stand von höchstens sieben zählen wir die folgenden Einsen bis maximal vier, wobei vier auch längere Folgen umfasst. Auf die erste Null nach mindestens vier Einsen muss noch eine Null folgen. Beginnt nach einem unvollständigen Muster ein neuer Versuch, zählt dieser erst wieder bei einem zulässigen Stand. Während einer laufenden Einsenfolge und unmittelbar nach der ersten Null eines möglichen Treffers ist der Stand größer als sieben. Es kann deshalb kein zweiter Anfang übersehen werden.

Seien $b_K$ und $u_K$ die Anteile der Treffer und der noch unentschiedenen Wörter unter den $64\cdot2^{K-10}$ Fortsetzungen bis Tiefe $K$. Satz 4 beziehungsweise die dortige Verzweigung in beide Paritäten rechtfertigt diese Gleichgewichtung. Dann liegt der gesuchte Anteil für beliebige Anfangszeiten im Intervall
$$[f+(1-f)b_K,\ f+(1-f)(b_K+u_K)].$$
Die Existenz der natürlichen Dichte folgt durch Einschließung, da $u_K$ höchstens der gegen null gehende offene Anteil aus Abschnitt 6.2 ist. Das Sieb und jeder endliche Worttest sind unabhängig durch teilerfremde Moduln. Der Grenzübergang benötigt keine Annahme über zufällige Paritäten einzelner unendlicher Bahnen.

| $K$ | Treffer bis $K$ | Direkter Zeuge zuerst | Noch unentschieden |
|---:|---:|---:|---:|
| 10 | 14 | 0 | 50 |
| 16 | 1 084 | 1 398 | 1 614 |
| 20 | 17 842 | 27 034 | 20 660 |

**Rechnerisch geprüft.** Mit $K=1024$ ergibt sich für den kombinierten Anteil, nach außen gerundet, das Intervall $[0{,}316775950998,\ 0{,}316775950999]$. Die entsprechende frühere Regel aus Abschnitt 6.5 erfasste rund $10{,}77\,\%$. Die Differenz folgt aus der Erweiterung der Transferregel. Sie ist kein Maß für die Nähe zu einem Beweis der Vermutung.

**Gegenprüfung.** efcheck.py zieht in einer zweiten Rekursion bei Schritt $j$ für jedes $4\le r\le j-2$ sämtliche noch offenen Wörter der Länge $j-r-2$ mit Stand $s\le7$ nach Anfügen von $1^r00$ vom Stand $s+10r-34$ ab. Die letzten beiden Nullen bilden das einzige Paar benachbarter Nullen innerhalb dieses Suffixes, die erste Ziffer ist eins. Daher kann kein früherer Treffer im Inneren enden. Der Stand kann während des Suffixes nicht auf null fallen. Beide Verfahren stimmen bei jedem $K$ von 10 bis 1024 überein. Für $K=10,16,20$ wurden daneben sämtliche zulässigen Reste direkt iteriert. Als separater Test bestätigten 31 249 passende $x<10^6$ die Treffgleichung und beide Wörter. Die Zählungen und der endliche Test sind in Python geprüft, die allgemeine Treffgleichung in Lean.

**Abhängigkeiten und Neuheit.** Satz 7 nutzt die Paarung $3v+2,v$ aus ED nach zwei Schritten und vergleicht nun unterschiedliche Anfangsstände. Die frühere Schranke aus EE motiviert die Wahl des Zeitpunkts und ist keine Voraussetzung des Beweises. Das Verfolgen von $n+1$ und das Sieben über bekannte Bahnen finden sich bereits bei [Barina 2025](https://doi.org/10.1007/s11227-025-07337-0). Der hier gegenüber ED zusätzliche Inhalt ist die Kombination aus dem Vorsprung sieben, der Größenabschätzung am beliebigen Zeitpunkt und der Erhaltung der Teilerfremdheit. Für die isolierte Treffidentität oder die kombinierte Regel wird keine Priorität beansprucht.

### 6.10 Der andere Ausgang nach der ersten geraden Eingabe (EG)

Bei $1^r01$ wirkt die Übertragung aus Satz 7 am Anfang nicht. Für diesen Fall gibt es eine zweite Möglichkeit. Wir bestimmen zuerst die dafür nötige Anzahl gerader Eingaben und konstruieren dann einen passenden Weg. Es gelten weiterhin $T,O_j,s_j,H,W,B$ aus den Abschnitten 6.1 und 6.4.

**Satz 8.** Seien $r\ge2$, $n>m\ge1$, $3^h\mid n-1$ und die ersten $r$ Eingaben ab $n$ ungerade. Ist die nächste Eingabe gerade und die darauf folgende ungerade, so gilt
$$z=T^r(n)=12a+2,\qquad y=T^{r+2}(n)=9a+2.$$
Denn $z$ ist 2 modulo 3 und 2 modulo 4. Für jedes $k$ mit $T^k(m)=y$ und $c=O_k(m)$, $e=k-c$ gilt
$$c\ge r+h+2,\qquad e\ge1,\qquad 3^h\le 2^{h+e-1}.$$
Für $h\ge2$ und $3\nmid m$ gilt sogar $e\ge3$. Bei $T^{k-2}(m)\ne z$ gilt unter diesen Zusatzbedingungen **$e\ge5$**. Diese letzte Schranke wird für unendlich viele Starts erreicht.

**Beweis der Vergleichsabschätzung.** Wir benötigen eine Erweiterung von Satz 6. Seien $A\ge1$, $An\le N<A(n+1)$ und $3^h\mid A(n-1)$. Die ersten $j$ Eingaben ab $N$ seien ungerade. Trifft ein Start $m<n$ nach $K$ Schritten auf $T^j(N)$, so gilt mit $C=O_K(m)$
$$C>j+h,\qquad 3^h\le A\,2^{K-C+h}.$$

Für die erste Ungleichung gilt $K>j$ nach Satz 6 beziehungsweise EE.noEarly. Setze $l=K-j$, $v=T^l(m)$, $p=O_l(m)$, $d=O_j(v)$ und $M=3^{j-d}$. Aus dem Fenster $MN\le v<M(N+1)$ aus Abschnitt 6.6 folgt
$$MAn\le v<MA(n+1).$$
Unter $C\le j+h$ gilt $p\le j-d+h$, also $3^p\mid MA(n-1)$. Schreibe $3^pt=MA(n-1)$. Dann ist $MA\le v-3^pt<2MA$. EE.pull und EE.compare liefern wie in Satz 6 einen positiven Start $u$ mit $m=u+2^lt$ und $3^p\le2^lMA$. Damit $2^lt\ge n-1$, ein Widerspruch.

Für die zweite Ungleichung entferne ein Anfangsstück der Bahn von $m$, bis der verbleibende Weg genau $j+h$ ungerade Eingaben hat. Seine Länge sei $K'$ und die Zahl gerader Eingaben $e'\le K-C$. Die eben verwendete Fensterrechnung benötigt bis einschließlich $3^p\le2^lMA$ bei $K'\ge j$ keine Größenannahme über den neuen Start. Mit den Parametern des Restwegs gilt $l=K'-j=h+e'$ und $3^p=3^hM$. Kürzen liefert die Behauptung.

**Die letzten zwei Schritte.** Wegen $r\ge2$ gilt $z\ge2n$. Daher sind $y$ und die möglichen direkten Vorgänger $6a+1,18a+4$ größer als $m$. Die beiden Vorgänger sind 1 modulo 3, können also nur durch Halbierung erreicht werden. Genau zwei Fälle bleiben.

| Wert zwei Schritte vor $y$ | Wort | Vergleichsstart $N$ | Länge $j$ | $A$ |
|---|---|---:|---:|---:|
| $12a+2$ | 01 | $n$ | $r$ | 1 |
| $36a+8$ | 00 | $2n+1$ | $r+1$ | 2 |

Die zweite Zeile benutzt $T^{r+1}(2n+1)=3T^r(n)+2$. Nach dem ersten Schritt steht die linke Bahn bei $3n+2$, danach bleibt die Beziehung $3x+2$ für jede ungerade Eingabe $x$ erhalten. In der ersten Zeile sind vor dem letzten Paar $c-1$ ungerade und $e-1$ gerade Eingaben verbraucht, in der zweiten $c$ und $e-2$. Einsetzen ergibt in beiden Fällen die zuerst behaupteten Schranken.

**Zusätzliche gerade Eingaben.** Für $h\ge2$ ist $n\equiv1\bmod9$ und $2n+1\equiv0\bmod3$. Kürze in jeder Zeile vor dem letzten Paar gemeinsame abschließende ungerade Schritte, bis auf der Partnerbahn eine gerade Eingabe folgt, rückwärts gelesen, oder die Vergleichsbahn ihren Start erreicht hat. Die Zahl der noch vorhandenen ungeraden Partnereingaben übertrifft die restliche Vergleichslänge um mindestens zwei. Bei positiver Restlänge ist der Vergleichswert $U$ gleich 2 modulo 3. Daher muss vor dem geraden Vorgänger $2U$ nochmals ein gerader Vorgänger $4U$ stehen. Bei Restlänge null ist $N=2n+1$ wegen der Teilerfremdheit unerreichbar. Im Fall $N=n$ ist der erste Vorgänger zwingend $2n$ und $2n\equiv2\bmod9$. Zwei unmittelbar vorausgehende ungerade Eingaben würden jedoch den Rest 8 modulo 9 erzwingen. Es werden daher auch hier mindestens zwei gerade Eingaben benötigt.

In der zweiten Zeile gilt bei Restlänge eins $U\equiv5\bmod9$, ab Restlänge zwei $U\equiv8\bmod9$. Somit ist $4U$ nie 8 modulo 9. Es muss noch eine dritte gerade Eingabe vor dem letzten Paar geben. Mit dem Paar selbst sind es mindestens fünf. $\square$

Zum Beispiel erzwingt $h=23$ auf dem gesamten Partnerweg mindestens 15 gerade Eingaben, denn $2^{36}<3^{23}<2^{37}$. Dies gilt unabhängig davon, ob die Präfixstände des Partners positiv sind.

### 6.11 Ein Partner mit genau fünf geraden Eingaben

**Satz 9.** In Satz 7 darf man zusätzlich die Klassen $136,4510\bmod6561$ als Ort des kleinsten zu 3 teilerfremden Gegenbeispiels ausschließen. Die Regel benötigt keine Beschränkung der Länge $r$ nach oben.

**Beweis.** Setze $n=136+2187b$ mit $b\ge0$, $b\not\equiv1\bmod3$. Für $m=127+2048b$ gilt $0<m<n$ und $3\nmid m$. Die ersten elf Eingaben ab $m$ bilden das Wort $1^7 0100$. Für $b=0$ ergibt die Iteration $T^{11}(127)=410$. Die affine Fortsetzung aus ED liefert
$$T^{11}(m)=410+3^8 b=3n+2.$$
Alle nichtleeren Präfixstände sind positiv, der Endstand ist $8\cdot10-3\cdot17=29$.

Bei einem kleinsten Gegenbeispiel bleibt nach Satz 7 nur $1^r01$ übrig. Eine erste gerade Eingabe existiert, da $r=v_2(n+1)$ endlich ist. Für $1^r00$ mit $r<4$ wäre der Dichtetest bereits bestanden. Vom Zwischenwert $3n+2$ aus folgen $r$ ungerade Eingaben und dann 00 wie in der zweiten Zeile von Satz 8. Also
$$T^{r+13}(m)=T^{r+2}(n),\qquad s_{r+13}(m)=10r-5=s_{r+2}(n)+2.$$
Der Partner bleibt im letzten Paar positiv, weil sein Endstand positiv ist. Danach erhält er denselben Zuwachs wie die Bahn von $n$. Somit würde $B(m)$ gelten. Das widerspricht der Minimalität. Da $v_3(n-1)=3$ und der Weg genau fünf gerade Eingaben enthält, erreicht dieser Weg die letzte Schranke von Satz 8. Der chinesische Restsatz erlaubt jede feste Länge $r\ge2$ mit dem Ausgang 01. $\square$

**Beispiel.** Für $n=23\,665\,663$ und $m=22\,161\,535$ ist $r=10$. Der erste gemeinsame Wert ist $1\,023\,511\,079$, erreicht nach 12 und 23 verkürzten Schritten mit den Ständen 93 und 95. Die Aussage über das erste Treffen wurde hier durch direkte Iteration geprüft. Für den Satz reicht die nachgewiesene Gleichheit der Endpunkte.

**Anteil in $H$.** Beide Klassen sind von den 618 Klassen des Siebs bis Tiefe 18 disjunkt. Geprüft wurde für jede Klasse $v\bmod3^j$ die Ungleichheit der Reste modulo $3^{\min(j,8)}$. Der ternäre Anteil steigt von $4757/98415$ auf $4838/98415$, denn die beiden Klassen tragen zusammen $2\cdot27/(10\cdot6561)=1/1215$ bei. In Abschnitt 6.9 wird nur $f$ ersetzt. Die dortige Formel berücksichtigt automatisch die Überschneidung mit späteren binären Treffern. Das neue Intervall ist $[0{,}317366836432,\ 0{,}317366836433]$. Die Verbesserung beträgt rund 0,0591 Prozentpunkte. Alle weiteren Familien des nächsten Abschnitts bleiben in dieser Zahl unberücksichtigt.

### 6.12 Eine konstruierbare Restklasse für jede Bewertung

Satz 9 erfasst nur die Bewertung drei. Für die in Abschnitt 6.7 gestellte Frage sind gerade beliebig große Bewertungen wichtig. Die folgende Konstruktion wählt zuerst den Weg und legt dann eine passende Restklasse fest.

**Satz 10 (Papierbeweis).** Zu jedem $h\ge0$ gibt es eine explizit konstruierbare Restklasse modulo $3^c$ mit $c\le7(h+1)+4$, deren positive Vertreter $n$ alle $v_3(n-1)=h$ erfüllen. Zu jedem solchen $n$ gibt es einen positiven Start $m<n$ mit $m\equiv2\bmod3$, der $3n+2$ in höchstens $10(h+1)+4$ verkürzten Schritten erreicht. Die nichtleeren Präfixstände sind positiv und der Endstand ist mindestens 40. Für $1^r01$ folgen von dort nur noch $r+2$ Schritte zum Treffpunkt. Für $h\ge2$ ist die Klasse mit der ternären Bedingung von $H$ vereinbar.

**Konstruktion und Beweis.** Setze $d=h+1$, $n=1+3^h t$. Der Zielwert ist $5+3^d t$. Starte zunächst bei $x=5$ und führe $d$ Rückwärtsschritte der Form
$$x\longmapsto (2^{e+1}x-1)/3,\qquad 0\le e\le3$$
aus. Jeder Schritt kehrt einen Block $10^e$ um. Wähle jeweils den kleinsten zulässigen Exponenten, der einen ganzzahligen, vor dem letzten Block zu 3 teilerfremden Wert liefert. Beim letzten Block fordere stattdessen, dass das Ergebnis nicht 2 modulo 3 ist. Aus einem zu 3 teilerfremden $x$ ergeben genau zwei der vier Exponenten einen ganzzahligen Wert. Die beiden Ergebnisse sind $v$ und $4v+1$, also verschieden modulo 3. Daher sind beide Auswahlaufgaben lösbar. Alle Ergebnisse sind positiv und ungerade.

Sei $v$ der Endwert und $E$ die Summe der Exponenten. Beginnt man die Rückrechnung bei $5+3^d t$, wird bei jedem Block der Zusatz mit $2^{e+1}/3$ multipliziert. Bis zum letzten Block bleibt er durch drei teilbar und am Ende ergibt sich
$$V=v+2^{d+E}t.$$
Setze $L=2E+4$ und bestimme $t$ eindeutig modulo $3^{L+1}$ durch $V\equiv-1\bmod3^{L+1}$. Die letzte Auswahl sichert $3\nmid t$. Dies definiert $n$ modulo $3^{h+L+1}$ und $c=d+L$. Jeder positive Vertreter hat $t>0$. Nun ist
$$m=2^L\frac{V+1}{3^L}-1$$
eine positive ganze Zahl mit Rest 2 modulo 3. Die ersten $L$ Eingaben sind ungerade und führen zu $V$, da $(V+1)/3^L$ gerade ist. Anschließend werden die Blöcke in umgekehrter Reihenfolge vorwärts durchlaufen.

Der lineare Faktor des gesamten Wegs ist $(3/2)^{L+d}/2^E>5$, denn $(3/2)^4>5$ und $(3/2)^2>2$. Daher $5m<3n+2\le5n$. Nach den ersten $L$ Eingaben sinkt der Stand nie unter $10L-17E=3E+40$. Da $E\le3d$, gelten $c\le7d+4$ und $c+E\le10d+4$. Bei einem Ausgang 01 benötigt der Partner für den Vergleich der beiden Endstände nur 27 Punkte am Zwischenwert $3n+2$. Die restliche Argumentation ist die aus Satz 9. $\square$

**Reichweite.** Für jedes feste $D$ wähle $h\ge D+5$ und lege zusätzlich $r\ge10$ mit Ausgang 01 fest. Die binäre Bedingung
$$n+1\equiv2^r w\bmod 2^{r+2},\qquad 3^r w\equiv3\bmod4$$
ist mit der konstruierten ternären Klasse kombinierbar. Somit erfasst Satz 10 unendlich viele Starts der in Abschnitt 6.7 beschriebenen Restfamilie für jedes solche Paar $(h,r)$. Die Konstruktion gibt jedoch keine Anweisung, die für jeden bereits vorgegebenen Wert von $t$ funktioniert. Für Starts der konstruierten Klasse mit Ausgang 01 ist $r+10(h+1)+6$ eine obere Schranke für die Zahl verkürzter Schritte der Partnerbahn bis zum gemeinsamen Wert. Dies ist keine Schranke für die Zeit bis zur 1.

**Prüfstatus und Abgleich.** EG.scaled, EG.terminal, EG.sharp und EG.cost formalisieren Satz 8 in der Parametrisierung $T^r(n)=12a+2$. EG.zeros beweist dabei auch die Verschärfung mit zwei geraden Eingaben aus Abschnitt 6.6 für die hier benötigten teilerfremden Starts. EG.entry, EG.join01, EG.reverseCredit, EG.exclude und EG.reduce prüfen die Übertragung und den Ausschluss in Satz 9. EG.choice prüft die lokale Auswahl in Satz 10. Seine übrigen Schritte sind auf Papier bewiesen. Die Dichteberechnung ist ein endlicher Ganzzahlvergleich mit dem Grenzargument aus Abschnitt 6.9.

egcheck.py prüfte 35 102 Treffen für $1\le m<n\le60\,000$ mit $r\ge2$ und $k\le100$. Darunter fielen 664 unter die Zusatzannahmen von Satz 8 und 27 benutzten den zweiten Weg. Die zwei festen Klassen wurden für jede Länge von 2 bis 100 geprüft. Für Satz 10 wurden 903 Kombinationen aus $0\le h\le300$ und $r\in\{2,10,31\}$ direkt zurückgerechnet und vorwärts iteriert. Diese Tests sind experimentelle Kontrollen.

Vorgängerbäume und ternäre Restklassen sind klassische Methoden. [Krasikov und Lagarias](https://websites.umich.edu/lagarias/doc/krasikov.pdf) untersuchen die Anzahl der Urbilder eines vorgegebenen Ziels unter einer Größenschranke. Hier hängen Ziel und Größenschranke vom selben $n$ ab und der Präfixstand ist zusätzlich vorgeschrieben. Der Vergleich mit EE und EF betrifft vor allem das skalierte Fenster und die zwei möglichen Endstücke. Die lokale Rückwärtsrechnung ist elementar. Der Literaturabgleich begründet keinen Neuheitsanspruch.

### 6.13 Vorgegebene Starts und ein Gegenbeispiel zur Treffregel (EH)

Satz 10 legt $t$ erst nach der Wahl des Weges fest. Jetzt sind $n>1$, $h=v_3(n-1)$, $t=(n-1)/3^h$ und $d=h+1$ vorgegeben. Ein **zulässiger Weg** ist ein Paar $(m,k)$ mit
$$1\le m<n,\quad 3\nmid m,\quad T^k(m)=3n+2,\quad s_k(m)\ge27,\quad
s_i(m)>0\quad(1\le i\le k).$$
Wir nennen einen Zeitpunkt $j$ ab $x$ offen, wenn $s_i(x)>0$ für $1\le i\le j$. Zeitpunkt null ist immer offen.

**Satz 11.** Ein kleinstes zu 3 teilerfremdes Gegenbeispiel zu $W$ hat keinen zulässigen Weg. Aber bereits $1135\in H$ hat ebenfalls keinen solchen Weg. Sogar jeder offene Zeitpunkt ab einem kleineren Start verfehlt alle offenen Bahnwerte ab 1135.

**Beweis.** Bei einem kleinsten Gegenbeispiel entfällt nach Satz 7 der Ausgang 00. EG.reverseCredit zeigt für den Ausgang 01, dass 27 Punkte am Wert $3n+2$ genügen, um das Scheitern des Dichtetests zu übertragen. Die positiven Präfixstände bis zum Treffen machen dann $m$ zu einem kleineren Gegenbeispiel. EH.reduce ergänzt damit Satz 5 und Satz 7 um den Ausschluss aller zulässigen Wege.

Für 1135 ist $h=4$, $t=14$. Die ersten 13 Eingaben sind $1111011011000$. Der Stand ist bis einschließlich Schritt 12 positiv und in Schritt 13 gleich $-5$. Die Menge der offenen Bahnwerte ist
$$\{1135,1703,2555,3833,5750,2875,4313,6470,3235,4853,7280,3640,1820\}.$$
Lean prüft für sämtliche $0\le m<1135$ die Vermeidung dieser Menge und von $3407=3\cdot1135+2$. Der Prüfer EH.clear beendet den Weg beim ersten nichtpositiven Stand. Ein ausgeschöpftes Budget ohne solchen Zeugen gilt als Fehlschlag. EH.test bestätigt den Erfolg für alle kleineren Starts mit Budget 81, EH.sound überträgt ihn auf **alle** offenen Zeitpunkte. Hier ist keine Vermutung über spätere Bahnwerte nötig. $\square$

Das Beispiel widerlegt die Forderung, dass stets ein solches Treffen vor dem ersten Dichtezeugen existiert. Es erfüllt $W(1135)$ und erreicht bei Schritt 13 bereits $910<1135$. Das Beispiel widerlegt weder eine Alternative aus direktem Zeugen und Treffen noch die Collatz-Vermutung.

**Endliche Suche bei vorgegebener Blockzahl.** Schreibe $C=O_k(m)$, $E=k-C$. Der Zielwert ist $T(2n+1)$. Die skalierte Abschätzung aus Satz 8 mit $A=2$, $N=2n+1$ und $j=1$ ergibt $C\ge h+2$. Für die Form aus Satz 10 erlauben wir jetzt beliebige $e_i\ge0$ und jedes $L$ mit
$$1^L(10^{e_1})\cdots(10^{e_d}),\qquad C=L+d,\quad E=\sum e_i.$$
Damit gilt $L\ge1$. Wegen der ersten $L$ ungeraden Eingaben teilt $2^L$ die Zahl $m+1$. Also
$$2^L\le n,\qquad 17E+27\le 10(L+d),\qquad k=L+d+E.$$
EH.budget beweist diese Grenzen sogar bei beliebiger Anordnung des Restworts mit $d$ Einsen. ehfixed.py durchsucht die angegebene engere Form vollständig. Es kehrt die $d$ Blöcke von $3n+2$ aus um und prüft am Ende alle möglichen $L$. Die Teilbarkeit durch $3^L$ und die Rückrechnung der ersten $L$ Einsen liefern höchstens ein $m$ je Wort. Das Programm prüft dessen Größe, Rest und alle Stände vorwärts.

### 6.14 Reichweite der Konstruktion aus Satz 10

Die Bezugsmenge ist jetzt jeweils die Gesamtheit der $n$ mit **exakt** der angegebenen Bewertung $h$. Der Anteil ist eine natürliche Dichte innerhalb dieser Menge. Dieselben Anteile gelten bei einer zusätzlichen festen binären Restklasse, etwa für einen festen Ausgang $1^r01$. Für die in der Tabelle betrachteten $h$ gilt stets $n\equiv1\bmod9$. Eine Einschränkung auf die 64 binären Klassen von $H$ ändert die Tabelle daher ebenfalls nicht.

| $h$ | Disjunkte Klassen bis $E=22$ | Anteil bei beliebigem $E$ | Davon zusätzlich zu ED bis 18 und Satz 9 |
|---:|---:|---:|---:|
| 3 | 284 | 1,2402882 % | 0,0056576 % |
| 4 | 480 | 0,4285583 % | 0,4285513 % |
| 5 | 736 | 0,0510188 % | 0,0510188 % |

**Rechnung.** Kehre die letzten $d$ Blöcke vom Hilfswert 5 aus um. Bei nichtganzzahligem Zwischenergebnis ist das Wort unmöglich, weil der Zusatz $3^dt$ in diesen Schritten nur ganzzahlige Beiträge liefert. Andernfalls ist der tatsächliche Zwischenwert $V=v+2^{d+E}t$. Für festes Restwort wähle das kleinste $L\ge1$, das alle Präfixbedingungen und den Endstand erfüllt und für das
$$3^{L+d}>3\cdot2^{L+d+E}$$
gilt. Die letzte Ungleichung sichert $m<n$ für alle hinreichend großen Vertreter, denn der lineare Faktor vom Start zum Ziel übersteigt drei. Ist er kleiner als drei, funktioniert das feste Wort nur für endlich viele $n$. Gleichheit ist wegen des positiven Zweierexponenten unmöglich.

Die Bedingung $3^L\mid V+1$ wählt genau einen Rest von $t$ modulo $3^L$. Ist er durch 3 teilbar, fällt er weg. Andernfalls bleiben zwei der drei Hebungen modulo $3^{L+1}$, denn $m=2^L(V+1)/3^L-1$ ändert sich pro Hebung um $2^{L+d+E}$. Größere $L$ bringen keine weiteren Klassen. Kürzt man die zusätzlichen ersten Einsen, bleibt die Teilerfremdheit erhalten, und die übrigen Bedingungen sind für das gewählte Minimum bereits geprüft.

Die vereinigten Klassen werden nach wachsendem Modul von Überdeckungen befreit. Jede verbleibende Klasse modulo $3^j$ hat Gewicht $1/(2\cdot3^{j-1})$ unter den nicht durch 3 teilbaren $t$. Für $E\ge23$ ist der gesamte Rest höchstens
$$\frac{\binom{23+d-1}{d-1}}{3^{\lceil(17\cdot23+27)/10\rceil-d}}\,
\frac{1}{1-(23+d)/72}.$$
Denn es gibt $\binom{E+d-1}{d-1}$ Verteilungen, jede trägt höchstens $3^{-L}$ bei, und die Untergrenze für $L$ wächst je Schritt mindestens um eins. Auch ein Grenzübergang über die endlich vielen Ausnahmen pro Wort ist zulässig. Bis $n\le X$ kommen nach Satz 11 nur $O_h(\log X)$ Werte für $L,E$ je Parameter vor. Die Anzahl der Wörter ist daher höchstens polynomial in $\log X$. Für eine obere Schranke verwendet man bei jedem Restwort bereits das kleinste $L$ aus den Standbedingungen **ohne** die Faktorbedingung. Dies schließt die Ausnahmen ein. Die Rundungsfehler der Progressionen sind in Summe $o(X)$. Zunächst schneidet man bei festem $E$ ab und lässt den Schnitt danach wachsen. Die Intervalle mit nach außen gerundeten Enden stehen in EHchecks.txt.

**Einordnung in $H$.** Für $0\le h\le5$ und $E\le22$ ergibt die Vereinigung mit dem ternären Sieb bis 18 und Satz 9 nach Beschränkung auf die zulässigen ternären Reste 2 200 disjunkte Klassen. Das ternäre Gewicht beträgt $332914198404763856/6754258588364960445$. In der Formel aus Abschnitt 6.9 ergibt sich das Intervall $[0{,}317460419666,\ 0{,}317460419667]$. Damit erhöht sich der durch diese Regeln ausgeschlossene Anteil möglicher kleinster Gegenbeispiele von rund 31,7367 auf 31,7460 Prozent. Die Tabelle oben bezieht sich hingegen auf die einzelnen Bewertungen und berücksichtigt alle $E$.

### 6.15 Eine Grenze auch für frei gewählte Paritätswörter

**Satz 12 (Papierbeweis mit rationaler Rechnung).** Sei $b>0$ beliebig fest. Erlaube alle zulässigen Wege aus Abschnitt 6.13 mit $k\le b n^{1/21}$, ohne die restliche Wortform vorzuschreiben. Die obere natürliche Dichte der erfassten Starts bei festem $h$ liegt unter den folgenden Grenzen.

| $h$ | Obere Schranke |
|---:|---:|
| 3 | 19,703 % |
| 4 | 11,235 % |
| 5 | 2,080 % |

Das gilt auch bei jeder zusätzlichen festen Restklasse modulo einer Zweierpotenz. Es ist eine Grenze für die Methode mit Zwischenziel $3n+2$. Für die engere Wortform aus Abschnitt 6.14 gilt die logarithmische Längenschranke ohnehin. Für freie Wortform und unbeschränkte Länge ist die Aussage offen.

**Lange Wege.** Setze $J=\lfloor\log_2 X\rfloor$. Jeder Weg mit $n\le X$ und $k>J$ beginnt bei einem $m<X$, das bis $J$ offen ist. Nach Satz 4 gibt es höchstens $2F(J,0)$ solche Starts. Nach EC.weight und EH.thin ist $F(J,0)\le(2\cdot967/1000)^J$. Jeder dieser Starts kann höchstens $1+bX^{1/21}$ verschiedene Ziele beitragen, da jeder Zeitpunkt höchstens ein $n$ bestimmt. Zusammen ergibt dies $o(X)$ wegen $2(967/1000)^{21}<1$. Hier wird die Frist tatsächlich benötigt.

**Kurze Wege.** Jedes zulässige Wort beginnt mit einer Eins. Es besteht aus $C$ Blöcken $10^{e_i}$ und hat $E=\sum e_i\le B_C=\lfloor(10C-27)/17\rfloor$. Die affine Darstellung mit einer wortabhängigen ganzen Zahl $a$ lautet
$$2^{C+E}(5+3^d t)=3^C m+a.$$
Wegen $p=C-d\ge1$ ergibt sich bei Lösbarkeit eine Klasse modulo $3^p$ für $t$. Höchstens zwei der drei Hebungen bleiben nach dem Teilerfremdheitstest, also beträgt das relative Gewicht höchstens $3^{-p}$. Eine zusätzliche binäre Bedingung ändert diese Schranke nach dem chinesischen Restsatz nicht. Der Rundungsfehler beträgt je Wort $O(1)$. Für $k\le J$ gibt es höchstens $\sum_{k\le J}F(k,0)=o(X)$ Wörter mit positiven Präfixständen. Daher dürfen die Gewichte zur oberen Abschätzung addiert werden.

Für die letzten $d$ Blöcke mit insgesamt $s$ Nullen sei $R_d(s)$ die Zahl der ganzzahligen Rückrechnungen ab 5. Wir zählen sie für $s\le28$ exakt und verwenden darüber die obere Schranke $\binom{s+d-1}{d-1}$. Die $p$ übrigen Blöcke enthalten höchstens $B_C-s$ Nullen. Das ergibt für $C\le420$ die obere Schranke
$$\sum_{C=d+1}^{420}3^{d-C}\sum_{s=0}^{B_C}
R_d(s)\binom{C-d+B_C-s}{C-d}.$$
Im Programm ist auch die harmlose zusätzliche Zeile $C=d$ enthalten. Für $C>420$ sei $z=3/8$. Eine Summation über alle Blocklängen mit Gewicht $z^E$ beschränkt die Anzahl der Wörter durch $z^{-10C/17}(1-z)^{-C}$. Mit dem Faktor $3^{d-C}$ folgt die geometrische Schranke $3^d(19/20)^C$, da $z^{-10/17}/(3(1-z))<19/20$. Die Summe ab 421 wird zum endlichen Ausdruck addiert. Die rationalen Vergleiche in ehcheck.py ergeben die Tabelle. $\square$

**Gegenprüfung und Reichweite.** Für alle $h=0,\ldots,5$ wurden die Rückwärtszahlen bis $s=28$ durch unabhängige Berechnung des affinen Zählers aus den Positionen der Einsen bestätigt. Die Klassen bis $E=22$ wurden auf beiden Wegen identisch gefunden. Beim Vergleich für vorgegebene Starts musste die Vorwärtskontrolle berücksichtigen, dass auch der erste der letzten $d$ Blöcke mit einer Eins beginnt. Nach dieser Korrektur ergeben beide Verfahren für $2\le n\le20\,000$ dieselben 1 507 Treffer der engeren Form. Diese Stichprobe ist eine Implementierungskontrolle.

Die Zählung schließt an die Paritätsargumente in EC und die Rückwärtswege in EG an. [Krasikov und Lagarias](https://websites.umich.edu/lagarias/doc/krasikov.pdf) untersuchen die Anzahl der Vorfahren eines festen Ziels. [Tao](https://arxiv.org/abs/1909.03562) untersucht die kleinsten erreichten Werte für fast alle Starts im Sinne der logarithmischen Dichte. Hier variieren Ziel und Größenbeschränkung gemeinsam, und die Aussage betrifft natürliche Dichten bei fester Bewertung und einer expliziten Zeitbedingung. Die Vergleiche belegen keine Priorität für diese Abschätzung.

### 6.16 Lange Partnerwege ohne Zeitgrenze (EI)

Satz 12 zählte für jeden Start alle infrage kommenden Zeitpunkte. Wir zählen nun die **verschiedenen erreichten Werte**. Die deterministische Fortsetzung eines Weges ermöglicht eine Abschätzung unabhängig von seiner Länge.

**Lemma 13 (Bild einer endlichen Teilmenge).** Sei $A$ eine endliche Menge von Starts und $S$ eine beliebige endliche Teilmenge der Vereinigung ihrer Vorwärtsbahnen. Dann gilt für jedes $J\ge0$
$$|S|\le J|A|+|T^J(S)|.$$
Wähle zu jedem Element von $S$ einen Weg ab $A$. Die Vereinigung $R$ dieser endlich vielen Wegstücke enthält $S$. Jeder Wert in $R$ gehört entweder zu den ersten $J$ Positionen ab einem Start oder ist das Bild unter $T^J$ eines früheren Werts in $R$. Daher
$$|R|\le J|A|+|T^J(S)|+|R\setminus S|.$$
Subtraktion liefert das Lemma. Die Längen der gewählten Wege treten in der Schranke nicht auf. Das Argument gilt für jede Abbildung einer Menge in sich. EI.compress prüft es für $T$.

**Satz 14 (Lean-geprüft).** Für $q\ge0$ sei $S_q$ die Menge der $x<32^q$, für die es ein $m<32^q$ und ein $k\ge5q$ mit $T^k(m)=x$ und $s_j(m)>0$ für alle $1\le j\le k$ gibt. Dann
$$|S_q|\le(5q+3)29^q.$$
Insbesondere ist $M|S_q|<32^q$, sobald $q>20+1000M$ für ein ganzzahliges $M\ge0$. Es gibt keine Annahme über die maximale Bahnhöhe oder die Rückkehrzeit.

**Beweis.** Setze $J=5q$. Alle benötigten Starts gehören zur Menge $A$ der bis Schritt $J$ offenen Zahlen unter $2^J$. Nach EC.uniform und EH.thin gilt
$$|A|\le F(J,0)\le (2\cdot967/1000)^{5q}\le29^q.$$
Zum Abschätzen des Bildes betrachten wir alle $x<2^J$. Ist $c=O_J(x)\le3q$, so folgt aus EE.bounds
$$2^J T^J(x)\le 3^c x+3^J-2^J,\qquad T^J(x)<2\cdot27^q.$$
Hier ist $(3/2)^5<27$. Die übrigen Eingaben zählen wir durch Gewichtung. Auf einem vollen Restklassensystem treten die Wörter der Länge $J$ je einmal auf. Alternativ beweist EI.moment die folgende Identität durch rekursive Teilung einer Folge mit ungerader Schrittweite in zwei Teilfolgen.
$$\sum_{x<2^J}3^{O_J(x)}2^{J-O_J(x)}=5^J.$$
Bei $c\ge3q$ ist das Gewicht mindestens $3^{3q}2^{2q}=108^q$. Es gibt höchstens $3125^q/108^q\le29^q$ solcher Eingaben. Das gesamte Bild hat also höchstens $2\cdot27^q+29^q$ Elemente. Lemma 13 liefert die Behauptung. EI.decay zeigt für $q\ge20$ zusätzlich $q(5q+3)29^q\le1000\cdot32^q$ durch Induktion. $\square$

**Folge für einzelne Bahnen.** Selbst ohne Präfixbedingung enthält eine einzelne Bahn unterhalb von $32^q$ höchstens $5q+2\cdot27^q+29^q$ verschiedene Werte. Hier genügt das Lemma mit einem Start und derselben Bildschranke. Die Bahn muss dazu weder beschränkt sein noch terminieren.

### 6.17 Gemeinsame Reichweite zweier Ziele bei unbegrenzter Weglänge

Für festes $h=v_3(n-1)$ schreiben wir wieder $n=1+3^h t$. In beiden Fällen verlangen wir $1\le m<n$, $3\nmid m$ und durchgehend positive Stände für die $k\ge1$ Schritte von $m$. Die Regel A verlangt $T^k(m)=n$. Die Regel B verlangt $T^k(m)=3n+2$ und $s_k(m)\ge27$. Die Buchstaben A und B bezeichnen hier nur die beiden Wegmengen. Der zweite Weg wird mit Satz 7 und EH.transfer kombiniert. Ein positiver Weg zum ersten Ziel überträgt das Scheitern des Dichtetests direkt.

**Satz 15 (Papierbeweis mit exakter Zählung).** Die relativen natürlichen Dichten beider Wegmengen, ihrer Vereinigung und ihres Schnitts existieren bei festem $h$. Sie ändern sich bei einer zusätzlichen festen binären Restklasse nicht. Die Tabelle gibt Prozente in der jeweiligen Bewertungsklasse an. Die ersten vier Spalten nach $h$ betreffen höchstens 28 Schritte und sind gerundet. Die letzte Spalte umfasst alle Weglängen und ist nach oben gerundet.

| $h$ | A bis 28 | B bis 28 | beide bis 28 | mindestens eine bis 28 | Obergrenze für mindestens eine, ohne Frist |
|---:|---:|---:|---:|---:|---:|
| 3 | 8,94171 % | 2,53011 % | 0,02808 % | 11,44374 % | 20,30826 % |
| 4 | 6,19157 % | 1,35913 % | 0,01353 % | 7,53718 % | 15,22286 % |
| 5 | 3,40094 % | 0,12168 % | 0,00201 % | 3,52062 % | 9,89509 % |

**Übergang zu unbegrenzter Zeit.** Für $n\le X$ sei $q$ minimal mit $32^q>3X+2$. Beide Zielwerte und alle zulässigen Starts liegen unter $32^q$. Jeder Zielwert mit einer Weglänge $k\ge5q$ gehört zu $S_q$. Da beide Zielabbildungen injektiv sind, betreffen diese Wege höchstens $2(5q+3)29^q=o(X)$ Zahlen. Für $k<5q$ ist die Summe der Rundungsfehler wie in Satz 12 durch ein konstantes Vielfaches von $\sum_{k<5q}F(k,0)=o(X)$ beschränkt. Beide Aussagen bleiben nach Einschränkung auf eine feste Bewertung und eine feste binäre Klasse gültig, da deren Schnitt positive Dichte besitzt.

Für A beziehungsweise B setze $b=0$ beziehungsweise $b=1$, $d=h+b$ und $z=1+4b$. Der Zielwert ist $z+3^d t$. Die Zahl $C$ ungerader Eingaben übersteigt $d$ nach Satz 6 mit $j=0$ beziehungsweise EH.necessary. Für ein festes Wort mit $E$ Nullen, $k=C+E$, gilt
$$3^C m+a=2^k(z+3^d t).$$
Die Ganzzahligkeit des zurückgerechneten Starts sichert die vorgegebenen Paritäten. Modulo zwei erzwingt die Gleichung die erste Parität, danach teilt man den entsprechend umgestellten Ausdruck durch zwei und fährt induktiv fort. Bei Lösbarkeit entsteht eine Klasse von $t$ modulo $3^{C-d}$. Von ihren drei Hebungen verhindert die Teilerfremdheit genau eine. Die Bedingung $3\nmid t$ kann die ganze Klasse ausschließen. Das relative Gewicht beträgt höchstens $3^{d-C}$. Für jedes feste Wort liefern nur $3^C>3^b2^k$ einen Beitrag positiver Dichte. Im umgekehrten Fall sind höchstens endlich viele Starts möglich. Gleichheit ist wegen $k>0$ unmöglich.

Die Gewichtssumme für $C>K$ ist wie in Abschnitt 6.15 höchstens $20\cdot3^d(19/20)^{K+1}$, auch wenn man die Faktorbedingung dafür ganz weglässt. Denn $17E\le10C$ genügt für diese Majorante. Für $C\le K$ gibt es nur endlich viele Wörter. Folglich verschwinden alle endlichen Ausnahmen bei festem $K$ im Dichtegrenzwert. Lässt man dann $K$ wachsen, konvergieren die Dichten der endlichen Vereinigungen zum unbeschränkten Wert. Für den Schnitt folgt die Aussage durch Addition und Subtraktion. Damit entfällt insbesondere die Frist in Satz 12.

**Zählung und Doppelzählungen.** Bis Länge 28 bilden wir die Vereinigung der Klassen von $t$ nach Entfernung von Überdeckungen. Für $h=3,4,5$ ergeben sich für die Vereinigung genau $1642052/14348907$, $120167/1594323$ und $18710/531441$. Die Schnitte haben die Gewichte $1343/4782969$, $647/4782969$ und $32/1594323$. Darüber hinaus addieren wir nur obere Schranken, ohne Disjunktheit verschiedener Wege anzunehmen.

Für $C\le420$ und $k>28$ zerlegen wir das Wort in einen Anfang mit $p=C-d$ Einsen und $e$ Nullen sowie die letzten $d$ Blöcke mit insgesamt $s$ Nullen. Die Zahl der positiven Anfänge ist durch $D(0,0)=1$ und
$$D(p,e)=D(p-1,e)+D(p,e-1)\quad\text{bei }10p>17e$$
gegeben, sonst null außerhalb des Ursprungs. Negative Indizes tragen null bei. Die letzten Blöcke werden für $s\le28$ rückwärts vom Wert $z$ aus erzeugt. Benötigt man am Ende mindestens $u$ Punkte, so genügen und erfordern die Eingaben $10^a$ am Anfang dieses Blocks mindestens $\max(1,u+17a-10)$ Punkte. Der Stand innerhalb des Blocks fällt nach dem ersten Schritt monoton. Der Anfang vor diesen Blöcken ist nichtleer. Die Endanforderung startet bei 1 oder 27. Für $s>28$ verwenden wir alle $\binom{s+d-1}{d-1}$ Verteilungen und lassen die zusätzliche Anforderung am Übergang weg. Insgesamt bleiben die Faktorbedingung und der vorgeschriebene Endstand in Kraft. Jeder so gezählte Weg erhält höchstens Gewicht $3^{-p}$. Hinzu kommt der geometrische Rest für $C>420$. $\square$

**Gesamtbereich $H$.** Die beiden Regeln bis Länge 28 ergeben nach der Einschränkung auf die ternären Reste von $H$ zusammen 535 308 disjunkte Klassen mit relativem Gewicht $21468896/215233605$. Hinzunahme der früheren Klassen aus Abschnitt 6.14, einschließlich längerer Wörter, ergibt 536 796 disjunkte Klassen mit Gewicht $224572253943591464/2251419529454986815$. Kombiniert mit den binären Ausschlüssen aus Abschnitt 6.9 liegt die Dichte dieser konkreten endlichen Auswahl ternärer Regeln samt EF im Intervall
$$[0{,}353685114136,\ 0{,}353685114137].$$
Das ist der Anteil von $H$, der mit diesen Regeln als Ort des kleinsten zu 3 teilerfremden Gegenbeispiels ausscheidet. Die zusätzlichen langen Wege aus der Obergrenze von Satz 15 sind hier nicht eingerechnet. Der Wert kann größer als jede Tabellenschranke sein, da $H$ weitere Bewertungen enthält und hier auch EF berücksichtigt wird.

**Kontrolle.** eicount.py rekonstruiert die letzten Blöcke rückwärts und kombiniert sie mit den affinen Anfängen. eiverify.py verzweigt vorwärts nach den beiden binären Hebungen eines Starts, unabhängig von der Blockzerlegung. Für alle sechs Kombinationen aus Bewertung und Ziel stimmen die Klassen bis Länge 28 als Mengen überein. Für die Restabschätzung wurden die letzten Blöcke zusätzlich über die Positionen der Einsen erzeugt und die Beiträge nach der Zahl zulässiger Nullen im Anfang statt nach dem einzelnen Präfixstand summiert. Beide Summen stimmen als rationale Zahlen überein. Die obere Grenze der Gesamtquote verwendet nur den unentschiedenen Zusatz aus Abschnitt 6.9 neben der unteren Grenze.

**Abgleich.** [Inselmann 2024](https://arxiv.org/abs/2402.03276) behandelt die Approximation der Collatz-Bahn für typische Starts über logarithmische Zeiträume. Die hier benötigte schwächere Bildabschätzung folgt direkt aus der Paritätszählung. Der Zusatz gegenüber EH ist die Anwendung von Lemma 13 auf die gesamte Vereinigung der Bahnen einer dünnen Startmenge. Weder die elementare Abzählung noch die Folgerungen werden als erstmalige Literaturergebnisse beansprucht.

### 6.18 Bewegliche Treffpunkte ohne feste Obergrenze für die Zielzeit (EJ)

**Satz 16 (Lean-geprüfte endliche Schranke).** Für $s\ge0$ sei $X_s$ die Menge der $n<32^{80s}$ mit einem Partner $m<n$ und Zeiten $i,k$ derart, dass

- $T^k(m)=T^i(n)$ und $k\ge405s$,
- der Weg von $m$ bis einschließlich Schritt $k$ offen ist, also $s_j(m)>0$ für $1\le j\le k$,
- entweder $i\le5s$ gilt oder der Weg von $n$ bis einschließlich Schritt $i$ offen ist.

Es gibt keine weitere Grenze für $i$ oder $k$. Dann gilt
$$|X_s|\le (810s+7)29^s32^{79s}.$$
Für jede natürliche Zahl $M$ gilt sogar $M|X_s|<32^{80s}$, sobald $s>20+162000M$.

**Beweis.** Bei $i\le5s$ ist $T^i(n)\le2^i n<32^{81s}$. Satz 14 mit $q=81s$ begrenzt die Zahl verschiedener möglicher Zielwerte durch $(405s+3)29^{81s}$. Ein Wert $y$ hat höchstens die Vorgänger $2y$ und $(2y-1)/3$. Die Summe der Anzahlen möglicher Vorgänger über die Tiefen null bis $5s$ ist je Ziel kleiner als $2^{5s+1}$. Die in Lean verwendete Liste darf auch überzählige Einträge haben. Aus $32\cdot29^{81}\le29\cdot32^{79}$ folgt für diesen Teil die Schranke $(810s+6)29^s32^{79s}$.

Bei $i>5s$ ist das Präfix von $n$ bis $5s$ offen. Es gibt höchstens $29^s$ solche Reste modulo $32^s$ nach Abschnitt 6.16. Jeder Rest tritt genau $32^{79s}$ Mal im vollen Intervall ab null auf. Addition beweist die erste Behauptung, auch bei Überschneidungen. Die zweite folgt aus $810s+7\le162(5s+3)$ und EI.decay. $\square$

**Folgerung auf Papier.** Setze $s=\lceil\log_2(n+1)/400\rceil$. Für fast alle $n\ge1$ hat jeder solche Treffpunkt mit offener Partnerbahn und zulässigem $i$ eine Partnerzeit $k<405s$. In der Schale $32^{80(s-1)}\le n<32^{80s}$ ist die Zahl der Ausnahmen höchstens die Schranke aus Satz 16. Die Summe über alle Schalen bis $s$ ist höchstens das Doppelte dieser Schranke, da sie sich je Schritt mindestens verdoppelt. Nach Division durch die untere Schalengrenze bleibt höchstens $2\cdot32^{80}(810s+7)(29/32)^s$, was gegen null geht. Dies beweist keine Existenz eines Treffens. Die Dichteabschätzung allein entscheidet auch kein einzelnes $n$.

### 6.19 Treffen mit einem einzigen Partnerschritt

**Satz 17 (Lean-geprüft).** Es gelte $m<n$, $3\nmid m$, der Weg von $m$ sei bis $k$ offen und
$$T^k(m)=T^i(n),\qquad s_k(m)\ge s_i(n).$$
Dann impliziert $B(n)$ die Aussage $B(m)$. Deshalb darf in der Restmenge von EH.reduce zusätzlich jedes solche Treffen ausgeschlossen werden. Für $n\ge1000$ genügt dafür bereits ein bis $i$ offener Weg mit
$$s_i(n)\le9,\qquad x=T^i(n)\equiv 2\ \text{oder}\ 8\pmod9.$$
In diesem Fall setzt man $k=1$ und $m=(2x-1)/3$.

**Beweis.** Für jedes $j>0$ gilt
$$s_{k+j}(m)=s_k(m)-s_i(n)+s_{i+j}(n)>0$$
unter $B(n)$. Bis $k$ ist die Positivität vorausgesetzt. EJ.reduce verwendet wie EH.reduce starke Induktion über die zu drei teilerfremden Starts. Die neue Regel beseitigt einen Kandidaten für das kleinste Gegenbeispiel. Sie liefert für sich keinen Zeugenzeitpunkt auf seiner Bahn.

Für die spezielle Regel liefert EJ.finiteControl die Invariante aus Abschnitt 6.9 bereits für ein endliches offenes Präfix. Mit $u=s_i(n)$ gilt $1000^u x^{10}\le1501^u n^{10}$. Für $0\le u\le9$ ist $1501^u 2^{10}<1000^u 3^{10}$, also $2x<3n$. Die Restbedingung ergibt $m\equiv1$ oder $5\pmod6$. Damit ist $m$ positiv, kleiner als $n$, ungerade und zu drei teilerfremd. Es gilt $T(m)=x$ und $s_1(m)=10\ge u$. $\square$

**Beispiel.** Für $n=487+512t$, $t\ge0$, führt Schritt neun zu $695+729t$. Derselbe Wert folgt nach einem Schritt aus $463+486t$. Die Stände sind 9 und 10. EJ.sample prüft die Übertragung für jedes $t$. Die Zugehörigkeit zu $H$ ist separat zu prüfen.

### 6.20 Anteil der ausgeschlossenen Kandidaten

**Satz 18 (Papierbeweis mit exakter Zählung).** Bezogen auf $H$ liegt die natürliche Dichte der folgenden Vereinigung im Intervall
$$[0{,}506634192328,\ 0{,}506634219913].$$

1. Die endlichen ternären Regeln aus Abschnitt 6.17.
2. Treffen aus Satz 17 mit $i=1$ und $1\le k\le16$.
3. Das binäre Muster EF aus Abschnitt 6.9 und die Ein-Schritt-Regel aus Satz 17, jeweils bis zum ersten direkten Dichtezeugen, bei beliebiger Zielzeit.

Die direkten Zeugen selbst werden weiterhin nicht als Ausschluss gezählt. Der Anteil misst die Reichweite dieser Regeln für das kleinste zu drei teilerfremde Gegenbeispiel zum Dichtetest.

**Ternäre Rechnung.** Da $n$ in $H$ ungerade ist, muss für ein offenes Partnerwort mit $d$ Einsen und Konstante $b$ aus $2^k T^k(m)=3^d m+b$ gelten
$$3^d m=2^{k-1}(3n+1)-b,\qquad 27d-17k\ge10.$$
Die rechte Seite muss durch $3^d$, aber nicht durch $3^{d+1}$ teilbar sein. Wie in Abschnitt 6.17 erzwingt die Ganzzahligkeit die Paritäten des Partners. Die lineare Ungleichung $0<m<n$ entscheidet sich für jedes Wort ab einer endlichen Grenze durch die Steigung und bei Gleichheit durch das konstante Glied. Endlich viele Randfälle ändern die Dichte nicht. Für konkrete Anwendungen sind Größe und Ganzzahligkeit immer zu prüfen.

Nach Zusammenfassung enthaltener Klassen bleiben für Regel 2 genau 212 disjunkte Klassen. Der Zuwachs nach Abzug von Regel 1 und der verbleibende Anteil $F_*$ lauten
$$\Delta=\frac{2783414}{215233605},\qquad F_*=\frac{1997731781961220309}{2251419529454986815}.$$

**Binäre Rechnung.** Ergänze die Zustände aus Abschnitt 6.9 um $x\bmod9$. Der gerade Schritt ist modulo neun $x\mapsto5x$, der ungerade $x\mapsto15x+5$. Nach zwei ungeraden Eingaben ist der Anfangswert modulo neun vergessen, weil der lineare Faktor durch neun teilbar ist. Früher kann die neue Regel bei positiver Zeit nicht greifen, denn nach einer ungeraden Eingabe ist der Stand 10 und eine anschließende gerade Eingabe beendet den offenen Weg. Zeit null wird ausgelassen, da die ternären Reste in $H$ die Regel dort ausschließen. Somit ist dieser Test allein aus dem Paritätswort bestimmbar.

Von 256 zulässigen Wörtern der Länge zwölf treffen 64 bereits nach EF und 18 weitere nach der Ein-Schritt-Regel. Unter den $64\cdot2^{374}$ zulässigen Wörtern der Länge 384 seien $b$ und $u$ die Anteile der Treffer bzw. der noch offenen Wörter ohne Treffer. Dann gilt nach dem chinesischen Restsatz und Abschnitt 6.9
$$1-F_*(1-b)\le\text{Dichte}\le1-F_*(1-b-u).$$
Die exakte Rechnung ergibt $0{,}443982708496\le b\le b+u\le0{,}443982739584$. Einsetzen der ungerundeten Zähler ergibt das angegebene Intervall. $\square$

**Kontrolle und Grenzen.** ejfilter.py verfolgt die Restklasse. ejaudit.py rekonstruiert sie stattdessen aus den letzten beiden ungeraden Positionen. Direkt nach der letzten Eins ist der Rest 8 bei gerader Zahl dazwischenliegender Nullen und 2 bei ungerader Zahl. Folgende Nullen multiplizieren mit 5 modulo neun. Die beiden Zählungen stimmen bei allen fünf geprüften Tiefen bis 384 überein. Für die ternären Überschneidungen verwendet ejcount.py Intervalle mit umgekehrter Ziffernfolge und ejaudit.py direkte Vergleiche der Restklassen auf Inklusion.

Für die zusätzliche Suche mit $1\le i\le12$ und $1\le k\le16$ gelten bei $2^i T^i(n)=3^c n+a$ die Bedingungen
$$2^i3^d m=2^k3^c n+2^k a-2^i b,\qquad 27(d-c)\ge17(k-i).$$
Beide Wege müssen bis zum Treffen offen sein. Für $d<c$ entscheiden sich die ternären Bedingungen ohne weitere Einschränkung an $n$. Insbesondere darf dieser Fall nicht ausgelassen werden. move.py vergleicht Wortpaare und ejverify.py hebt die Zielprogressionen rückwärts an. Bei allen $256\cdot12$ Präfixmengen stimmen die Ergebnisse überein. In den 174 nach dem binären Test bis zwölf verbleibenden Klassen erbringt $i\ge2$ nach Abzug der Regeln 1 und 2 innerhalb dieses Fensters keinen weiteren Beitrag positiver Dichte. Allein EF und die beiden endlichen ternären Regeln ergeben rund 42,33347 %. Die Erweiterung auf beliebige Zielzeiten für einen Partnerschritt ist hier entscheidend.

**Experiment.** Bei der direkten Suche in $H$ bis 200 000 hatten 1 750 Startwerte ein Treffen im genannten Fenster. Die asymptotische Restklassenrechnung stimmte dort in jedem Einzelfall mit der Suche überein. Für 1135 fand sich wie in Satz 11 kein Treffer. Der direkte Zeuge bei Schritt 13 bleibt nötig.

**Literatur und Eigenanteil.** Die Siebe nach Potenzen von zwei und drei sowie das Verwerfen schon bekannter Bahnen gehören zur etablierten Verifikation, vgl. [Barina 2025](https://doi.org/10.1007/s11227-025-07337-0). Das Treffen von Bahnen ist auch Gegenstand der [Arbeit über gleiche Gesamtstoppzeiten](https://arxiv.org/abs/1709.02979). Hier dürfen die beiden Treffzeiten verschieden sein. Gegenüber EF und EI sind der Vergleich der beiden Präfixstände, die Beschränkung auf zu drei teilerfremde Partner und die überlappungsfreie Rechnung für den konkreten Teilschritt maßgeblich. Eine allgemeine Priorität ist nicht nachgewiesen.

### 6.21 Beliebig lange Folgen ungerader Partnerschritte (EK)

Ein Partnerschritt mit ungerader Eingabe kann den Stand um zehn erhöhen. Um einen Stand $s>0$ zu erreichen, braucht ein rein ungerader Weg daher mindestens $r=\lceil s/10\rceil$ Schritte. Wir zeigen, dass sich bei offenem Zielpräfix mit mindestens einer geraden Eingabe **jede** solche Übertragung schon mit dieser kürzesten Länge realisieren lässt.

**Lemma 19 (Lean-geprüft).** Es sei $n\ge1000$ und das Präfix bis $i$ offen. Für $c=O_i(n)$, $x=T^i(n)$ und $s=27c-17i$ gilt
$$2^s(x+1)^{10}\le3^s(n+1)^{10}.$$
Die Ungleichung ist strikt, sobald $c<i$.

**Beweis.** Bei Zeit null herrscht Gleichheit. Für ungerades $x$ gilt $2(Tx+1)=3(x+1)$, und der Stand steigt um zehn. Dadurch bleibt jede strikte Ungleichung strikt. Ist $x$ gerade, so setzt ein offener nächster Schritt $s>17$ voraus. Für $x<n$ ist die neue Ungleichung wegen $Tx<n$ und $s-17>0$ strikt. Für $x\ge n$ gelten
$$2000(Tx+1)\le1001(x+1),\qquad 3^{17}1001^{10}<2^{17}2000^{10}.$$
Damit ist $(Tx+1)^{10}<(2/3)^{17}(x+1)^{10}$. Die Behauptung folgt mit dem neuen Stand $s-17$. $\square$

**Satz 20 (Lean-geprüft).** Unter den Voraussetzungen des Lemmas mit $c<i$ existiert ein Treffen nach Satz 17 mit einem Partnerwort $1^k$ beliebiger Länge genau dann, wenn
$$3^r\mid x+1,\qquad t=(x+1)/3^r,\qquad 3\nmid 2^r t-1.$$
Der Partner $m=2^r t-1$ funktioniert dann mit $k=r$.

**Beweis.** Ein Weg mit lauter ungeraden Eingaben hat die Darstellung $m+1=2^k u$, $x+1=3^k u$ mit ganzzahligem $u>0$. Sie folgt aus der iterierten ungeraden Gleichung und der Teilerfremdheit der Potenzen von zwei und drei. Umgekehrt erzeugt $m+1=2^k u$ durch Halbieren des Zweierfaktors und Multiplizieren mit drei genau dieses Präfix. Wegen $10k\ge s$ ist $k\ge r$. Für $k=r$ ist die Restbedingung vorausgesetzt, für $k>r$ gilt $t=3^{k-r}u$ und damit $2^r t-1\equiv2\pmod3$. In der Gegenrichtung ergibt Lemma 19
$$m+1=(2/3)^r(x+1)<(2/3)^r(3/2)^{s/10}(n+1)\le n+1.$$
Der Partner ist positiv, der Stand nach $r$ Schritten mindestens $s$, und jeder nichtleere Präfixstand ist positiv. Auch der Grenzfall $s=10r$ ist erfasst. $\square$

| Minimaler Wert $r$ | Stand $s$ | Zulässige Reste von $x$ | Partner $m$ |
|---:|---:|---|---|
| 1 | 1 bis 10 | $2,8\pmod9$ | $(2x-1)/3$ |
| 2 | 11 bis 20 | $17,26\pmod{27}$ | $(4x-5)/9$ |
| 3 | 21 bis 30 | $26,80\pmod{81}$ | $(8x-19)/27$ |

**Wann muss geprüft werden?** Für $n\in H$ ist ein rein ungerader Partner zum Ziel $n$ unmöglich. Bei einer einzigen ungeraden Eingabe aus einem zu drei teilerfremden Start wäre das Ergebnis 2 oder 8 modulo neun, bei mindestens zwei Eingaben stets 8. Diese Reste fehlen in $H$. Enden die beiden Wege mit einer ungeraden Eingabe, so lassen sich beide letzten Schritte wegen Injektivität auf den ungeraden Zahlen streichen. Beide Stände sinken dabei um zehn. Ein Partner der Länge null kann einen positiven Zielstand nicht decken. Deshalb genügt die Prüfung **unmittelbar nach einer geraden Eingabe**. EK.first beweist dies für alle Längen. EK.frontier ersetzt die universelle Aufgabe auf $H$ durch die äquivalente Aufgabe auf den nach EH verbleibenden Starts ohne solches Signal. Die Äquivalenz bezieht sich wie EJ.reduce auf den rekursiven Zähler.

Das einzige weitere offene Partnerwort mit höchstens drei Eingaben ist $110$. Es erfüllt $8x=9m+5$, also $x\equiv4\pmod9$. Für $i=0$ müsste $n\equiv4\pmod{27}$ sein und damit $3\mid m$. Für $i>0$ entstand $x$ zwingend durch Halbierung, da jedes ungerade Argument auf 2 modulo drei führt. Der letzte Schritt kürzt sich auf beiden Seiten, die beiden Stände steigen dabei um 17. Es bleibt ein Treffen mit $11$ einen Schritt früher. EK.cancel110 beweist diese Redundanz.

### 6.22 Gemischte Partnerwörter

**Satz 21 (Lean-geprüft).** Seien die Wege von $n\ge1000$ und $m\ge1$ bis $i$ bzw. $k$ offen, $3\nmid m$ und $T^i(n)=T^k(m)=x$. Setze $d=O_k(m)$. Für eine ganze Zahl $b\ge0$ gelte
$$s_i(n)\le b\le27d-17k,\qquad 2^{10k}3^b<3^{10d}2^b.$$
Dann ist $m<n$ und das Treffen erfüllt Satz 17.

**Beweis.** Stets gilt $3^d(m+1)\le2^k(x+1)$. Jeder ungerade Schritt liefert Gleichheit für seinen Faktor, jeder gerade $2(Ty+1)=y+2>y+1$. Mit Lemma 19 ergibt sich
$$3^{10d}(m+1)^{10}\le2^{10k}(x+1)^{10}\le 2^{10k}(3/2)^b(n+1)^{10}<3^{10d}(n+1)^{10}.$$
Die übrigen Voraussetzungen des Treffens stehen in den Annahmen. $\square$

Für neun gemischte Wörter prüfen wir die Bedingung bei $b=27d-17k-1$. Die drei ersten Gruppen besitzen eine gerade Eingabe, die letzte zwei.

| $d$ | $k$ | $b$ | Wörter |
|---:|---:|---:|---|
| 3 | 4 | 12 | 1101 |
| 4 | 5 | 22 | 11011, 11101 |
| 5 | 6 | 32 | 110111, 111011, 111101 |
| 5 | 7 | 15 | 1101101, 1110101, 1111001 |

**Beispiel auf Papier.** Für $n=23743+65536t$ und $m=16903+46656t$, $t\ge0$, liefern die Schritte 15 bzw. 5 denselben Wert $42788+118098t$. Auf der kleineren Bahn lautet das Wort $11101$ mit Stand 23, auf der größeren ist der Stand 15. Einsetzen der beiden kleinsten Vertreter und die affine Fortsetzung aus Abschnitt 6.4 beweisen die Identitäten. Die größere Bahn hat vor ihrem direkten Zeugen bei Schritt 16 weder ein Signal aus Satz 20 noch einen EF-Treffer. Damit illustriert das Beispiel die zusätzlichen Möglichkeiten gemischter Wörter. Für die Zählung in $H$ sind weiterhin die ternären Anfangsbedingungen zu berücksichtigen.

### 6.23 Dichte der Ausschlüsse und Kontrolle

**Satz 22 (Papierbeweis mit exakter Ganzzahlrechnung).** Wir behalten die beiden endlichen ternären Regeln aus Satz 18 mit Restanteil $F_*$ und das EF-Muster bei. Anstelle der Ein-Schritt-Regel prüfen wir Satz 20 nach jeder geraden Eingabe eines offenen Präfixes. In der letzten Zeile kommen die neun Wörter aus Satz 21 hinzu, ebenfalls nach geraden Eingaben, mit $d<c$ und dem tabellierten Grenzwert $b$. Die Tabelle gibt nach außen gerundete Prozentintervalle in $H$ für die Vereinigung der jeweiligen Ausschlüsse an.

| Partnerregel zusätzlich zu EF und den ternären Regeln | Untergrenze | Obergrenze |
|---|---:|---:|
| Bisherige Regel aus Satz 18 | 50,663419 % | 50,663422 % |
| $r\le1$, einschließlich Stand 10 | 51,211805 % | 51,211809 % |
| $r\le2$ | 51,335904 % | 51,335908 % |
| $r\le3$, einschließlich aller Möglichkeiten bis Länge drei | 51,342684 % | 51,342687 % |
| Beliebiges $r$ | 51,343690 % | 51,343815 % |
| Beliebiges $r$ und neun gemischte Wörter | 52,191686 % | 52,191789 % |

**Begründung.** Bei $e=i-c\ge1$ gilt $r=c-\lfloor17e/10\rfloor$, also $r+1\le c$. Ist das Paritätswort fest, so hängen die Zielreste modulo $3^c$ nicht mehr vom Startwert ab. Das folgt aus $2^ix=3^cn+a$. Es genügt deshalb bei $r\le5$, die Bahn modulo $729=3^6$ mit dem Inversen von zwei fortzuschreiben. Beliebige Initialisierung ist zulässig, weil jede abgefragte Potenz höchstens $3^c$ ist. Bei $r>5$ ignoriert die untere Rechnung das Signal, die obere wertet bereits $x\equiv-1\pmod{729}$ als möglichen Treffer. Diese notwendige Bedingung wird nur nach geraden Eingaben verwendet. Die echte Dichte existiert, da sich für jede feste Zeit alle erforderlichen Restklassen endlich bestimmen lassen und der Anteil der offenen Wege ohne bisherigen Treffer gegen null geht.

Für ein gemischtes Wort mit $2^kx=3^dm+a'$ prüfen wir, ob $2^kx-a'$ durch $3^d$, aber nicht durch $3^{d+1}$ teilbar ist. Wegen $d<c$ genügt derselbe Zustandsraum. Für jedes feste Präfix ist der Quotient für hinreichend große $n$ positiv, da $x$ mit $n$ wächst. Bei einem individuellen Test muss die Positivität geprüft werden. Der Grenzübergang erfolgt zuerst für feste Tiefe und dann über die verschwindende offene Restmenge. Auf diese Weise werden keine unendlich vielen endlichen Ausnahmen stillschweigend entfernt.

Nach dem ersten Treffer oder dem ersten direkten Zeugen stoppen wir wie in Abschnitt 6.9. Alle Wörter müssen die ersten zehn Schritte offen überstehen, auch bei früheren Treffern. Bei Tiefe 384 seien $h,w,u$ die Anzahlen der Treffer, der zuerst eingetretenen direkten Zeugen und der verbliebenen offenen Wörter. Die Summe ist $2^{380}$. Für die Untergrenze verwenden wir $1-F_*(w+u)/2^{380}$ aus der unteren Rechnung, für die Obergrenze $1-F_*w/2^{380}$ aus der oberen. Die Unabhängigkeit vom endlichen ternären Sieb folgt für jedes feste Präfix aus dem chinesischen Restsatz. Das letzte Intervall vor Umrechnung in Prozent lautet
$$[0{,}521916860635,\ 0{,}521917882038].$$
Dies ist eine Schranke für die angegebene Regelauswahl. Sie begrenzt weder alle denkbaren gemischten Partner noch den tatsächlichen Anteil der Starts mit $W(n)$. $\square$

**Unabhängige Kontrolle.** ekcount.py berechnet Restbedingungen aus den Wortkonstanten. ekaudit.py enumeriert mögliche Partnerstarts bis zu einem vollen gemeinsamen Periodenmodul, zählt die Paritätswörter aus den ersten zehn Schritten direkt und verfolgt $x+1$. Die drei Anzahlen stimmen bei allen in ekcheck.py verglichenen Tiefen überein. Eine zunächst auch nach ungeraden Schritten angewandte Hilfsbedingung für die Obergrenze wurde auf gerade Eingaben beschränkt. Nur die korrigierte Fassung geht in die Tabelle ein.

**Experiment.** Unter 4 606 Starts in $H$ bis 200 000 bestätigte die vollständige Rückrechnung der ungeraden Vorgänger an allen offenen Zielzeiten die jeweilige Minimallänge. Bei 1 318 Starts war die kleinste über alle Zielzeiten gefundene Länge eins, bei sechs war sie zwei. Alle 154 geprüften Vorkommen des Wortes $110$ ließen sich wie vorhergesagt kürzen. Das Beispiel 1135 blieb ohne Treffer.

**Abgleich.** Rückwärtsbäume und Dichteabschätzungen gehören zu den Methoden von [Applegate und Lagarias](https://websites.umich.edu/lagarias/doc/3x%2B1bound.pdf). Die lokale Rückrechnung und das Sieben nach kleinen Potenzen sind etablierte Techniken, siehe auch [Barina 2025](https://doi.org/10.1007/s11227-025-07337-0). Gegenüber EJ entfällt für rein ungerade Partner die Suche über alle Längen. Die strikte Höhenabschätzung nach der ersten geraden Eingabe rechtfertigt den Gleichheitsfall. Die genannten Dichten beziehen sich auf das spezielle $17/27$-Kriterium mit den Bedingungen von $H$. Eine Erstveröffentlichung dieser mathematischen Ideen ist nicht nachgewiesen.

### 6.24 Eine gerade Eingabe bei beliebig langen ungeraden Blöcken

**Folgerung 23 (Papierbeweis, in Satz 22 nur für die dort aufgeführten Wörter berücksichtigt).** Für ein offenes Partnerwort mit $d$ Einsen und $e$ Nullen sei $\Delta=10d-17e-s$ der Vorsprung vor dem Zielstand. Die strikte Bedingung von Satz 21 mit $b=s$ gilt bei $\Delta\ge1$ und $e\le10\Delta$. Denn
$$\frac{3^{10d}2^s}{2^{10(d+e)}3^s}=(3/2)^\Delta(3^{17}/2^{27})^e\ge(3^{171}/2^{271})^\Delta>1.$$
Die letzte Ungleichung ist eine direkte ganzzahlige Rechnung. Insbesondere genügt ein einziger Punkt Vorsprung für eine gerade Eingabe.

Sei $x=T^i(n)$ bei einem offenen Zielpräfix mit $n\ge1000$ und $s=s_i(n)>0$. Für das Partnerwort $1^a0\,1^j$ mit $a\ge2$ und $j\ge1$ fordern wir strikten Vorsprung. Für jedes $1\le j\le v_3(x+1)$ genügt genau ein Test. Setze
$$t=(x+1)/3^j,\qquad Z=2^{j+1}t-1,\qquad A_j=\max\{2,\lceil(s+18)/10\rceil-j\}.$$
Ein zulässiger kleinerer Partner mit diesem Schlussblock existiert genau dann, wenn
$$3^{A_j}\mid Z,\qquad 3\nmid 2^{A_j}(Z/3^{A_j})-1.$$

**Beweis.** Rückwärts durch den Schlussblock gelangt man zu $y=2^jt-1$. Vor der Halbierung steht $2y$, somit $2y+1=Z$. Der erste Block verlangt $3^a\mid Z$ und bestimmt $m=2^a Z/3^a-1$. Die Offenheit an der Halbierung verlangt $10a>17$, der strikte Endvorsprung $10(a+j)-17\ge s+1$. Dies ergibt genau $a\ge A_j$. Bei einer Lösung mit $a>A_j$ ist $Z/3^{A_j}$ durch drei teilbar und der verkürzte Partner damit zu drei teilerfremd. Bei $a=A_j$ steht diese Bedingung im Test. Umgekehrt liefert der Test einen positiven Partner mit offenem Wort und striktem Vorsprung. Seine Größe folgt aus Satz 21 und der vorstehenden Potenzrechnung. $\square$

**Gegenprobe.** ekone.py verglich die Regel für jeden Schlussblock mit der vollständigen Rückrechnung über beide ungeraden Blöcke. Für 4 606 Starts in $H$ bis 200 000 gab es 100 148 offene positive Zielzeiten. In 4 938 dieser Paare aus Start und Zeit existierte ein solches Wort. Es gab keine Abweichung. Mehrere Zeiten pro Start sind möglich. Die Zahl ist keine zusätzliche Ausschlussquote.

### 6.25 Gleiche Stände und ein kleinerer Partner (EL)

Wir schreiben $c=O_i(n)$, $E=i-c$, $x=T^i(n)$ und $s=s_i(n)$ für die Zielbahn. Auf der Partnerbahn stehen $d=O_k(m)$ und $e=k-d$. Eins und Null bezeichnen weiterhin ungerade und gerade Eingaben von $T$.

**Satz 24 (Lean-geprüft).** Für $n\ge1000$ und jedes offene Präfix bis $i$ gilt
$$(40+\min(4,E))\,2^s(x+1)^{10}\le40\cdot3^s(n+1)^{10}.$$
Ist $e\in\{1,2\}$ und $E\ge2e$, so genügt bei offenem Partnerweg mit $3\nmid m$ und $T^k(m)=x$ bereits $10d-17e\ge s$, um $m<n$ und damit die Übertragung aus Satz 17 zu erhalten.

**Beweis.** Bei einer Eins bleiben die beiden Seiten im gleichen Verhältnis. Bei einer Null mit Eingabe $y\ge n$ wächst der Vorfaktor links um höchstens den Faktor $41/40$. Wie in Lemma 19 gelten $2000(Ty+1)\le1001(y+1)$ und nun
$$41\cdot3^{17}1001^{10}\le40\cdot2^{17}2000^{10}.$$
Bei $y<n$ ist $Ty<n$ und der neue Stand mindestens eins. Daher genügt schon $44\cdot2\le40\cdot3$. Dies beweist die Invariante.

Setze $b=10d-17e$. Da $b\ge s$, gilt die Invariante auch bei Ersetzung von $s$ durch $b$. Für $e=1,2$ gilt $40\cdot2^{27e}<(40+2e)3^{17e}$. Mit $k=d+e$ folgt
$$40\cdot 2^{10k}3^b<(40+2e)3^{10d}2^b.$$
Die untere Schranke $3^d(m+1)\le2^k(x+1)$ aus Satz 21 und die Invariante ergeben daher $(m+1)^{10}<(n+1)^{10}$. $\square$

**Gleichheitsbeispiel.** Für jedes ganzzahlige $t\ge0$ treffen sich
$$n=4399+2^{31}t,\qquad m=4235+16\cdot3^{17}t$$
nach 31 bzw. vier Schritten bei $7148+3^{20}t$. Beide Stände sind 13. EL.tie prüft die Familie. Der Partner benutzt $1101$. Die Restbedingungen für $H$ sind bei der Anwendung gesondert zu prüfen.

### 6.26 Eine gerade Eingabe ohne Längengrenze

**Satz 25 (Lean-geprüft).** Für $1^a0\,1^j$ mit $a\ge2$, $j\ge1$ fordere einen Vorsprung von mindestens $\delta$ Punkten mit $\delta\ge0$. Es sei $s>0$ bei offenem Zielpräfix, $n\ge1000$ und entweder $\delta>0$ oder $E\ge2$. Setze
$$A_j=\max\{2,\lceil(s+17+\delta)/10\rceil-j\}.$$
Eine Übertragung nach Satz 17 mit diesem Schlussblock existiert genau dann, wenn
$$x+1=3^j t,\qquad 2^{j+1}t-1=3^{A_j}u,\qquad 3\nmid 2^{A_j}u-1$$
für positive ganze $t,u$ gilt. Es kommt nur $j=v_3(x+1)$ infrage. Ist dieser Wert null, gibt es keinen solchen Schlussblock.

**Beweis.** Die Rückrechnung und die Verkürzung aus Folgerung 23 gelten unverändert mit der neuen Schwelle. Falls der ursprüngliche Anfang länger war, ist $u$ ein Vielfaches von drei, also der neue Partner $2\pmod3$. Die Größenbedingung folgt bei striktem Vorsprung aus Satz 21 und sonst aus Satz 24. Wegen $A_j\ge2$ ist $2^{j+1}t\equiv1\pmod3$, also $3\nmid t$. Damit ist der Exponent eindeutig. EL.criterion beweist beide Richtungen mit dem tatsächlichen Paritätsweg, EL.unique die Eindeutigkeit. $\square$

**Abzug der rein ungeraden Fälle.** Für $\delta=0$, $E\ge2$ und $10j\ge s$ liefert derselbe Wert $t$ bereits den rein ungeraden Partner $2^jt-1$. Denn $2^jt\equiv2\pmod3$. Die Striktheit aus Lemma 19 gilt auf der Zielbahn. Bleibt ein neuer Treffer, so ist $10j<s$, also
$$A_j+j=\lceil(s+17)/10\rceil=c-\lfloor17(E-1)/10\rfloor<c.$$
Damit ist die in Arbeitsfassung 12 offene Frage nach Fällen mit $A_j+j\ge c$ für diese Erweiterung entschieden. Sie tragen nach Abzug der rein ungeraden Treffer nichts zusätzlich bei. EL.overlap und EL.short formalisieren den Schluss. EL.frontier reduziert den rekursiven Dichteschritt äquivalent auf die verbleibenden Starts.

**Zielzeiten.** Für die Vereinigung mit den rein ungeraden Regeln genügen Zielzeiten nach gerader Eingabe. Ein gemeinsamer letzter ungerader Schritt kann gekürzt werden, ohne den Standunterschied zu ändern. Bleibt $1^a0$, so ist sein Ende 1 modulo drei. Der letzte Schritt der Zielbahn war daher ebenfalls gerade und kann bis zum rein ungeraden Fall gekürzt werden. An Zielzeit null ist $1^a0$ in $H$ unmöglich. Denn $2n+1=3^a u$ erfordert $n\equiv4\pmod9$, also in $H$ sogar $n\equiv4\pmod{27}$. Dann ist $a=2$ und $4u-1$ durch drei teilbar. Bei $j\ge1$ und Zielzeit null bleibt nur $n\equiv5\pmod9$, woraus $j=1$ und $t\equiv2\pmod3$ folgen. Das widerspricht $3\mid4t-1$. Nach der ersten geraden Eingabe ist das Ziel 1 modulo drei, weil zuvor mindestens eine Eins auftrat. Erst ab $E=2$ ist am Ende eines geraden Schritts ein Schlussblock mit $j\ge1$ möglich.

### 6.27 Reichweite nach Abzug der Überschneidungen

**Satz 26 (Papierbeweis mit exakter Zählung).** Behalte die endlichen ternären Regeln, EF und alle rein ungeraden Partner aus Satz 22. Ergänze Satz 25 mit $\delta=0$ und die drei Wörter $1101101,1110101,1111001$ bei gerader Zieleingabe und $c>5$, jetzt auch bei gleichem Stand. Dann liegt die natürliche Dichte der Ausschlüsse in $H$ im Intervall
$$[0{,}524216179278,\ 0{,}533486204850].$$
Gegenüber der Obergrenze von Satz 22 beträgt der gesicherte Zuwachs mindestens 0,229829 Prozentpunkte. Das Intervall misst die Reichweite der genannten Regeln für das kleinste zu drei teilerfremde Gegenbeispiel. Direkte Zeugen zählen weiterhin gesondert.

**Beweis.** Für die drei Wörter mit zwei Nullen bleibt bei striktem Vorsprung Satz 21 anwendbar. Bei Gleichheit liefert $10(c-5)=17(E-2)$ wegen $c>5$ sogar $E\ge12$. Dann greift Satz 24.

Wir speichern $x$ modulo $3^8=6561$. Für die Untergrenze prüfen wir die zulässigen Wörter mit $d\le\min(7,c-1)$. Zu jedem Wort mit $2^k x=3^d m+B$ prüfen wir die Teilbarkeit von $2^kx-B$ durch $3^d$ und die Nichtteilbarkeit durch $3^{d+1}$. Die Steigung ist für jedes feste Präfix positiv. Bei konkreten Starts bleibt $m>0$ zu prüfen. Da $d<c$, ist der Test aus der Paritätsfolge allein bestimmbar. Die Fälle mit mehr ungeraden Eingaben lassen sich für die Obergrenze gemeinsam abschätzen.

Ein noch nicht erfasster rein ungerader Treffer benötigt $r\ge8$. Bei einem zusätzlichen Treffer aus Satz 25 gilt nach Abzug aller rein ungeraden Wege $A_j+j\ge8$. Beide Möglichkeiten erfordern $c\ge9$ und $s>53$. Im ersten Fall ist $x+1\equiv0\pmod{6561}$. Im zweiten Fall gilt
$$2^{j+1}(x+1)-3^j=3^{A_j+j}u.$$
Damit genügt für die obere Rechnung, bei diesen Schwellen nach einer geraden Eingabe auch dann einen Treffer anzunehmen, wenn $x+1\equiv0$ oder $2^{j+1}(x+1)\equiv3^j\pmod{6561}$ für eines der sieben $j=1,\ldots,7$ gilt. Größere $j$ sind durch den Nullrest abgedeckt. Diese acht Reste sind notwendige Bedingungen für die noch fehlenden Fälle. Sie können zusätzliche, tatsächlich unerreichbare Treffer mitzählen.

Nach Tiefe 192 liegen $2^{188}$ gleichgewichtete Fortsetzungen der 64 zulässigen Anfangswörter vor. Wir zählen wieder den ersten Treffer, den ersten direkten Zeugen oder den offenen Rest. Die Vorbedingung der Positivität bis Schritt zehn bleibt auch bei frühen Treffern bestehen. Der Grenzübergang und die Multiplikation mit dem verbliebenen ternären Anteil $F_*$ erfolgen wie in Satz 22. Für die untere Grenze verwenden wir ausschließlich sichere Treffer, für die obere einschließlich der Hilfsreste alle noch nicht durch einen direkten Zeugen ausgeschiedenen Wörter. Die natürliche Dichte existiert, weil jedes endliche Zeitfenster nur endlich viele maßgebliche Wortlängen benötigt und der offene Rest gegen null geht. $\square$

**Kontrolle.** elcount.py verwendet affine Wortkonstanten, elcheck.py erzeugt die Zielreste durch Vorwärtsiteration der zulässigen Partnerstarts und zählt mit $x+1$. Ein Startmodul $3\cdot2^9$ deckt die Wortparitäten und die Teilerfremdheit ab. Die unbekannten längeren Wege werden in der zweiten Rechnung durch die letzten acht Einsen mit höchstens einer dazwischenliegenden Null abgeschätzt. Die drei Anzahlen stimmen bei den gemeinsamen Prüftiefen 12, 16, 64, 128 und 192 in beiden Rechnungen exakt überein. Das Intervall beruht auf einer endlichen Abschätzung und enthält keinen statistischen Stichprobenfehler.

**Experiment.** elverify.py prüfte die 100 148 offenen positiven Zielzeiten aus Abschnitt 6.24. Bei striktem Vorsprung gab es 4 938 Treffer an 1 591 verschiedenen Starts, mit Gleichheit 4 987 Treffer an 1 602 Starts. Die 49 zusätzlichen Zielzeiten sind keine 49 verschiedenen Startwerte. Diese Zählung betrifft nur das betrachtete Wortmuster vor Abzug anderer Filter.

### 6.28 Zwei gerade Eingaben bei beliebigen Blocklängen

**Satz 27 (Lean-geprüft, EM.criterion, EM.normal und EM.table).** Sei $E\ge4$, $s>0$ bei offenem Zielpräfix und $n\ge1000$. Betrachte Wörter $1^a0\,1^b0\,1^j$ mit $j\ge1$, $b\ge0$, ohne negativen Standunterschied am Ende. Es genügen höchstens zwei Prüfungen. Schreibe $x+1=3^J t$ mit $3\nmid t$. Bei $J=0$ gibt es keine Lösung. Andernfalls setze $Z=2^{J+1}t-1$.

| Lage der Nullen | Bedingung | $j$ | $b$ | $V$ |
|---|---|---:|---:|---|
| getrennt | $3\mid Z$ | $J$ | $v_3(Z)$ | $2^{b+1}(Z/3^b)-1$ |
| benachbart | $J\ge2$ | $J-1$ | 0 | $3Z$ |

Für jede zulässige Zeile setze
$$A=\max\{2,4-b,\lceil(s+34)/10\rceil-j-b\}.$$
Die Zeile liefert genau dann einen Partner, wenn $3^A\mid V$ und $m=2^A(V/3^A)-1$ nicht durch drei teilbar ist.

**Beweis.** Bei getrennten Nullen erzwingt die Rückrechnung des Schlussblocks mit der letzten geraden Eingabe wie in Satz 25 den Exponenten $j=J$. Weiter gilt $Z=3^b u$. Der erste Block erfordert $3^a\mid 2^{b+1}u-1$, also $3\nmid u$. Das bestimmt $b$ eindeutig. Bei benachbarten Nullen ist stattdessen $3^a\mid 2^{j+2}((x+1)/3^j)-3$ nötig. Wegen $a\ge2$ muss der Quotient $(x+1)/3^j$ durch drei, aber nicht durch neun teilbar sein. Damit gilt $j=J-1$ und der Ausdruck ist $3Z$.

Die beiden offenen Stände nach den Nullen erfordern $10a>17$ und $10(a+b)>34$. Der Endvergleich erfordert $10(a+b+j)-34\ge s$. Zusammen ergeben diese Bedingungen $a\ge A$. Die Verkürzung auf $A$ erhält die Teilerfremdheit wie in Satz 25. Rückrechnung und anschließende Vorwärtsiteration liefern die verlangten Paritäten. Der Start ist positiv und nach Satz 24 kleiner als $n$. $\square$

**Experiment und Abgrenzung.** eltwo.py verglich die minimalen Kandidaten mit vollständiger Rückrechnung für alle 43 193 offenen positiven Zielzeiten mit mindestens vier geraden Eingaben in der bisherigen Stichprobe. In 1 010 Fällen gab es eine mögliche Zeile, in vier Fällen beide. Die Rückrechnung bestätigte jeweils auch die Anfangslänge und den Partner. Die allgemeine Zwei-Nullen-Regel ist in Satz 26 nur für die dort genannten drei Wörter berücksichtigt.

**Folgerung 28 (Lean-geprüft unter den Rückrechnungsgleichungen).** Für jede Zeile aus Satz 27, die weder durch einen rein ungeraden Partner mit $j$ Schritten noch durch einen Partner $1^b0\,1^j$ am selben Ziel erfasst ist, gilt
$$A+b+j=\lceil(s+34)/10\rceil=c-\lfloor17(E-2)/10\rfloor\le c-3.$$

**Beweis.** Schreibe jetzt für beide Zeilen $x+1=3^j t'$, $2^{j+1}t'=3^b u+1$ und $2^{b+1}u=3^A v+1$. Bei benachbarten Nullen ist $t'=3t$. Der Kandidat $2^jt'-1$ ist in beiden Fällen teilerfremd zu drei. Für $b\ge1$ folgt dies aus der zweiten Gleichung, für $b=0$ aus $3\mid t'$. Also gilt $10j<s$, da sonst der rein ungerade Weg genügt. Zudem gilt $10(b+j)<s+17$. Bei $b\le1$ folgt dies sofort. Bei $b\ge2$ ist $2^b u-1$ nach der dritten Gleichung teilerfremd zu drei und würde andernfalls nach Satz 25 als Partner mit einer Null genügen. Mithin sind sowohl $4+j$ als auch $2+b+j$ höchstens $\lceil(s+34)/10\rceil$. Einsetzen in die Definition von $A$ liefert die Gleichheit, $E\ge4$ die Schranke. EL.shortTwo beweist die Gleichheit zur aufgerundeten Länge und die strikte Schranke $A+b+j<c$ direkt aus den Gleichungen und den beiden Ausschlüssen. $\square$

**Gegenprobe.** Unter den 1 018 erfolgreichen Kombinationen aus Zielzeit und Tabellenzeile blieben nach Abzug aller rein ungeraden Partner und aller Partner aus Satz 25 am selben Ziel 730. Alle erfüllten die Formel, davon 635 mit mehr als fünf ungeraden Eingaben. Überschneidungen an anderen Zielzeiten sind in diesen Zahlen noch enthalten. Sie erlauben keine Aussage über den Dichtezuwachs.

**Literatur und Eigenanteil.** Die Abhängigkeit der Rückwärtsbäume von den Resten modulo Dreierpotenzen ist aus [Applegate und Lagarias](https://websites.umich.edu/~lagarias/doc/applegateI.pdf) bekannt. Die vorliegende Rechnung untersucht die zusätzliche Forderung an alle Präfixstände und die Größe eines zu drei teilerfremden Partners. Gegenüber EK sind die Gleichheitsfälle, die Eindeutigkeit der Schlusslänge bei einer Null und der Abzug der bereits rein ungeraden Wege neu in diesem Manuskript. Eine Priorität gegenüber der gesamten Literatur ist nicht nachgewiesen.

### 6.29 Der zusätzliche Anteil nach Abzug aller früheren Treffer (EM)

**Satz 29 (Papierbeweis mit exakter Zählung).** Erweitere Satz 26 an offenen Zielzeiten unmittelbar nach einer geraden Eingabe mit $E\ge4$ um sämtliche Partner aus Satz 27. Die relative natürliche Dichte der Ausschlüsse in $H$ liegt in
$$[0{,}524426534182,\ 0{,}534278060047].$$
Der Zuwachs gegenüber der tatsächlichen Regelmenge aus Satz 26 beträgt mindestens **0,0164558821 Prozentpunkte**.

**Beweis.** Schreibe $L$ für die bisherigen Ausschlüsse und $M$ für die erweiterte Menge. Bei einem neuen Treffer können wir nach Satz 27 die erste Blocklänge verkürzen. Folgerung 28 gibt $d\le c-3$. Für $d\le7$ genügt daher dieselbe Rechnung modulo $3^8$ wie zuvor. Neue Wörter mit $d\ge8$ verlangen $c\ge11$ und $s>36$. Für die obere Abschätzung betrachten wir die letzten acht Einsen einschließlich der dazwischenliegenden Nullen. Bei höchstens einer Null genügen die acht Reste aus Satz 26, jetzt mit der niedrigeren Schwelle. Bei zwei Nullen ergibt zweimaliges Einsetzen der Gleichungen aus Folgerung 28
$$2^{j+b+2}(x+1)\equiv 3^{b+j}+2^{b+1}3^j\pmod{6561},\qquad 1\le j,\quad 0\le b,\quad b+j\le7.$$
Damit sind alle unbekannten Fälle nach oben erfasst. Eine unabhängige Vorwärtsiteration sämtlicher Paritätsmöglichkeiten für das Schlussstück bestätigte die Restmenge. Bei der Entwicklung deckte dieser Vergleich eine Vertauschung der beiden Dreierpotenzen auf. Die Gleichung oben und sämtliche Endwerte verwenden die korrigierte Formel.

Seien $M_-$ die sichere Teilmenge mit den abgeschnittenen Wortlängen und $L_+,M_+$ die jeweiligen Obermengen aus den Resttests. Die beiden Rechnungen aus Abschnitt 6.27 stimmen bei den Tiefen 12, 16, 64, 128 und 192 in allen drei neuen Varianten überein. Aus den Anzahlen der Erstreignisse und dem offenen Rest folgen mit $F_*$ aus Satz 18 die folgenden nach außen gerundeten Schranken.

| Menge | verwendete Schranke |
|---|---:|
| $M_-$ | $\ge 0{,}524426534182$ |
| $M_+$ | $\le 0{,}534278060047$ |
| $M_-\cup L_+$ | $\ge 0{,}533650763671$ |
| $L_+$ aus Satz 26 | $\le 0{,}533486204850$ |

Es gilt $M_-\setminus L_+\subseteq M\setminus L$. Die letzten beiden Zeilen geben durch Subtraktion den behaupteten Mindestzuwachs. Der Vereinigungsfilter zählt jeden Start nur einmal, auch wenn die beiden Methoden zu verschiedenen Zeiten greifen. Der Grenzübergang folgt wie in Satz 26. $\square$

### 6.30 Endliche Partnersuche mit beliebig vielen geraden Eingaben

Bei $n\ge1000$ sei $i$ eine feste offene Zielzeit einschließlich der Möglichkeit $i=0$. Wie zuvor sei $x=T^i(n)$ und $s=27O_i(n)-17i$. Für einen Weg von $m$ nach $x$ schreiben wir $k=d+e$ mit $d$ ungeraden und $e$ geraden Eingaben. Wir verlangen zunächst nur $3\nmid m$ und
$$10d-17e\ge s+z,\qquad z\in\mathbb N,\quad z\ge1,\qquad e\le10z.\tag{R}$$
Weder $m<n$ noch positive Zwischenstände werden vorausgesetzt. Diese Regel umfasst nicht die Gleichheitsfälle aus Satz 24. Sie ist auch bei positivem Vorsprung eine Einschränkung.

**Lemma 30 (Lean, EM.suffix und EM.compress).** Zu jedem Weg nach (R) gibt es einen Schlussabschnitt mit gleichem Endpunkt, positivem Stand nach jedem nichtleeren Präfix, zu drei teilerfremdem Start $y<n$ und Endstand zwischen $s+z$ und $s+z+9$.

**Beweis.** Wähle den spätesten Schnitt, nach dem noch mindestens $s+z$ Punkte erreicht werden. Der Schlussabschnitt ist nicht leer. Hätte er ein nichtleeres Präfix mit Stand höchstens null, könnte man später schneiden. Der erste Schritt bringt also zehn Punkte. Entfernen dieses Schrittes unterschreitet die Schwelle, woraus die obere Schranke folgt. Teilerfremdheit bleibt unter $T$ erhalten. Die Zahl der geraden Eingaben ist nicht gestiegen. Damit liefert die Potenzungleichung aus Folgerung 23 zusammen mit Satz 21 die strikte Größenabschätzung. EM.ratio und EM.gap prüfen diese Ungleichung für beliebige Längen. $\square$

**Satz 31 (Lean, EM.finite, EM.uniform und EM.canonical).** Jeder Weg nach (R) erfüllt
$$2^k\le(x+1)^{9756},\qquad 2^e\le(n+1)^{3600}.$$
Definiere
$$z_e=\max(1,\lceil e/10\rceil),\qquad d_e=\left\lceil\frac{s+z_e+17e}{10}\right\rceil.$$
Es existiert genau dann ein Weg nach (R), wenn für eines der endlich vielen $e$ mit $2^e\le(n+1)^{3600}$ und ein $y<n$ mit $3\nmid y$ gilt
$$T^{d_e+e}(y)=x,\qquad O_{d_e+e}(y)=d_e.$$
Die Äquivalenz betrifft die Existenz. Verschiedene Startwerte und Paritätswörter können dieselbe Länge haben.

**Beweis.** Aus $2^{9757}<3^{6156}$ folgt für nichtnegative ganze $K,D,Y$ die Implikation
$$6156K\le9756D,\quad 3^D\le2^K Y\quad\Longrightarrow\quad 2^K\le Y^{9756}.$$
Dazu vergleiche $2^{9757K}$ mit $3^{6156K}$ und $(2^KY)^{9756}$ und kürze $2^{9756K}$. Für $K=k,D=d$ gilt $271d\ge171k$ nach (R), und Satz 21 liefert $3^d\le2^k(x+1)$. Dies beweist die erste Schranke.

Für die zweite setze $K=10k-s$, $D=10d-s$. Nun ist $10D\ge171e$ und $K=D+10e$, also wieder $271D\ge171K$. Aus $3^{10d}\le2^{10k}(x+1)^{10}$ und $2^s(x+1)^{10}\le3^s(n+1)^{10}$ folgt $3^D\le2^K(n+1)^{10}$. Damit ist $2^K\le(n+1)^{97560}$. Wegen $271e\le10K$ ergibt Potenzieren mit zehn und Vergleich der 271. Potenzen die behauptete Schranke.

Wähle nun unter allen Zeugen die kleinste Zahl $e$ und ersetze $z$ durch $z_e$. Das Kürzen in Lemma 30 erhält wegen der Minimalität die Zahl $e$. Im Intervall $[s+z_e,s+z_e+9]$ liegt genau eine Zahl der Form $10d-17e$. Daher ist $d=d_e$. Die Umkehrung folgt direkt aus der Aufrundung. $\square$

**Grenze des Ergebnisses.** Die Schranke für $e$ gilt gleichzeitig für alle offenen Zeiten, doch die Länge $d_e+e$ hängt über $s$ von $i$ ab. Es folgt keine Frist für $i$. EM.limit1135 beweist mit Satz 11, dass selbst die Suche nach (R) ohne vorgegebene Anfangsgröße und ohne Präfixbedingungen bei 1135 an keiner offenen Zielzeit Erfolg hat. Der direkte Zeuge kommt dort in Schritt 13. EM.frontier ergänzt den rekursiven Dichteschritt um die Vermeidung von (R) und Satz 27. Offen bleibt der direkte Zeuge auf der Restmenge.

**Experiment.** Bei festem $z=1$ bestimmten wir für jeden der 4 606 Starts in $H$ bis 200 000 die kleinste Zahl $e\le10$ über alle 104 754 offenen Zielzeiten einschließlich Zeit null. Eine Rückwärtsrechnung maximierte den Stand ohne Präfixbedingung. Die zweite Rechnung verfolgte alle kleineren zu drei teilerfremden Starts vorwärts, solange der Stand positiv und $e\le10$ blieb. Die minimalen Zahlen stimmten an jeder Zielzeit überein.

| Minimales $e$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | kein Treffer bis 10 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Starts | 1288 | 820 | 66 | 86 | 67 | 33 | 11 | 20 | 16 | 16 | 7 | 2176 |

Somit erfassten $3\le e\le10$ weitere 256 Starts gegenüber $e\le2$ bei gleichem striktem Test. Hier sind andere Filter und Gleichheitsfälle nicht abgezogen. Diese Stichprobe fließt nicht in Satz 29 ein.

**Einordnung.** [Applegate und Lagarias, Lower bounds for the total stopping time of 3x+1 iterates](https://websites.umich.edu/lagarias/doc/3x%2B1bound.pdf) verwenden beschnittene Rückwärtsbäume und den Anteil ungerader Eingaben. Diese Bausteine sind bekannt. Satz 14 behandelte die Anzahl verschiedener Zielwerte im Grenzübergang. Satz 31 liefert dagegen für die engere Regel (R) eine punktweise endliche Suche. Der Zusatz gegenüber Folgerung 23 besteht in der Kürzung ohne anfängliche Präfixannahme, der gleichmäßigen Schranke und der Festlegung einer einzigen Länge je $e$. Eine Priorität gegenüber der gesamten Literatur ist ungeklärt.

## 7. Prüfstand und nächste Lücke

| Aussage | Stand in Lean 4.19.0 |
|---|---|
| Kosten, markierter Block und Test | DX.cover, DX.avoid, DX.cutoff, EA.extract und EA.bound |
| Gültige Listen jeder Länge, gewöhnliche Schritte und Äquivalenz | EA.total, EA.ordinary, EA.certificate und EA.equivalence |
| Ausschluss und lokale Faktoren | DY.residual, DY.prune, DZ.split, DZ.gainP, DZ.gainS und EA.safe |
| Umformung der Dichteschwelle bei vorgegebener Zählidentität | DZ.leaf |
| Ausschluss unendlicher Pfade und endliche Verzweigung | EB.twos, EB.eventuallyFails, EB.excluded und EB.finiteBranch |
| Endlichkeit und vollständige Überdeckung bei festem B | EB.finiteTree, EB.complete und EB.finiteHits |
| Rekursion, ungerade Schrittweiten und Schranke | EC.meaning, EC.uniform, EC.ternary, EC.weight und EC.blocks |
| Ausgangsreste und Zählerverteilung | EC.classes und EC.distribution |
| Mittelwert, Zählung bis 1024 | Papierargument und Python mit rationaler Arithmetik |
| Übertragung am Treffpunkt und Reduktion des Dichteschritts | ED.meet, ED.minimal und ED.reduce |
| Anteil ausgeschlossener Kandidaten | Analytische Rechnung und zwei endliche Aufzählungen |
| Untergrenzen für Treffen während der ersten Anstiegsfolge | EE.obstruction und EE.extra |
| Mindestens zwei gerade Eingaben für $h\ge2$ und Übertragung auf Zwischenzeiten | Papierbeweis |
| Treffen mit zwei Schritten Versatz und Übertragung bei Stand bis sieben | EF.meeting, EF.shortcut, EF.control, EF.smaller, EF.restrict und EF.reduce |
| Dichte der kombinierten Ausschlüsse | Papierargument mit zwei ganzzahligen Rekursionen in efcheck.py |
| Notwendige Anzahl ungerader und gerader Eingaben bei 01 | EG.terminal, EG.sharp, EG.cost |
| Zwei zusätzliche Restklassen und reduzierte Zielaussage | EG.join01, EG.exclude, EG.reduce |
| Konstruktion je Bewertung | EG.choice für die lokale Auswahl, sonst Papierbeweis und Python-Kontrolle |
| Übertragung, notwendige Anzahl ungerader Eingaben und Budget | EH.transfer, EH.reduce, EH.necessary und EH.budget |
| Gegenbeispiel zur universellen Treffregel | EH.test, EH.sound, EH.example1135 und EH.target1135 |
| Längenabhängige Dichteschranke | EH.thin, EH.horizonRate und EH.geometric für die Potenzvergleiche, Papierbeweis und Python für die übrige Rechnung |
| Verschiedene erreichbare Werte bei unbegrenzter Weglänge | EI.compress, EI.moment, EI.few, EI.unlimited, EI.rate und EI.negligible |
| Gemeinsame Dichte beider festen Ziele | Papierbeweise, exakte rationale Schranken in eicount.py und eiverify.py |
| Bewegliche Treffpunkte bis zum ersten direkten Zeugen | EJ.early, EJ.late, EJ.moving und EJ.negligible. Übergang über die Schalen auf Papier |
| Übertragung und ein Partnerschritt | EJ.transfer, EJ.reduce, EJ.sample, EJ.finiteControl, EJ.margin und EJ.one |
| Anteil in Satz 18 | Papierbeweis und exakte Python-Zählung. Das Zahlenintervall ist nicht in Lean formalisiert |
| Verschobene Höhenabschätzung und reine ungerade Wege | EK.control, EK.pureMatch, EK.criterion, EK.first, EK.cancel110, EK.frontier |
| Gemischte Wege | EK.lower, EK.mixed und EK.gaps. Folgerung 23 mit EM.ratio und EM.gap für den strikten Vergleich |
| Anteil in Satz 22 | Papierbeweis, zwei unabhängige Zählungen der Ereignisse mit gemeinsamer Umrechnung der Anteile in ekcheck.py |
| Höhenabschätzung und Standgleichheit | EL.control, EL.credit, EL.tie |
| Ein gerader Schritt mit positivem Schlussblock | EL.realize, EL.criterion, EL.unique, EL.short, EL.frontier. Dies schließt den Ein-Nullen-Test aus Folgerung 23 ein |
| Dichte in Satz 26 | Papierbeweis und exakte Python-Zählung. Der Zahlenwert ist nicht in Lean formalisiert |
| Zwei gerade Schritte in Satz 27 | EM.criterion und EM.table mit EL.credit, Kontrollrechnung in eltwo.py |
| Restlänge bei zwei geraden Schritten | EL.shortTwo unter den Gleichungen aus Satz 27 |
| Dichte und Zuwachs in Satz 29 | Exakte Python-Rechnung und Papierbeweis |
| Beliebige Anzahlen gerader Eingaben unter (R) | EM.suffix, EM.compress, EM.finite, EM.uniform, EM.minimal und EM.canonical |
| Grenze und verbleibende Reduktion | EM.limit1135, EM.frontier |
| Vollständige Liste der Treffer und Implementierung | Python mit Kontrollrechnung |

Die in checks.txt ausgewiesenen Axiome sind auf propext, Classical.choice und Quot.sound beschränkt. Der offizielle Hauptsatz bleibt offen. Die verbleibende Hauptlücke ist eine Vorwärtsaussage, die beliebige Starts erfasst. Eine feste Grenze B kann das nicht leisten, denn ihre Trefferliste ist endlich. Auch die Vereinigung dieser Listen erfasst nach Konstruktion nur Starts mit einem ersten Treffer. Der reine Restklassenfilter ist durch Satz 4 ausgeschöpft. Die analytischen Abschätzungen aus Abschnitt 5 sind davon unabhängig zu prüfen.

**Lauf vom 24. Dezember 2026, 06:31 Uhr MEZ.** Schwerpunkt war das erste Treffen unmittelbar nach dem Fenster aus EE und seine Formalisierung. Satz 7 schließt den Fall $1^r00$ für $r\ge4$ bei Stand höchstens sieben für ein kleinstes Gegenbeispiel aus. Für den Dichteschritt fehlt weiterhin der Nachweis, dass für jedes nach Satz 5 verbleibende $n$ entweder $W(n)$ gilt oder ein Zeitpunkt aus Satz 7 existiert. Das ist eine hinreichende, durch die Reduktion auch äquivalente Zielaussage.

**Lauf vom 24. Dezember 2026, 07:30 Uhr MEZ.** Schwerpunkt war das Ende $1^r01$. Sätze 8 bis 10 geben notwendige Kosten, zwei feste Klassen und eine Klasse pro Bewertung. Die endgültige Lücke im Dichteschritt ist weiterhin der Nachweis von $W(n)$ auf der in EG.reduce angegebenen Restmenge. Satz 10 verkleinert diese auf Papier zusätzlich.

**Lauf vom 24. Dezember 2026, 08:31 Uhr MEZ.** Schwerpunkt war die Überdeckung für vorgegebenes $t$. Satz 11 widerlegt die allgemeine Treffregel vor dem ersten Dichtezeugen. Abschnitt 6.14 quantifiziert die Überschneidungen. Satz 12 begrenzt auch frei gewählte Wörter mit wachsender Frist. Die offene Aussage lautet weiterhin, dass jedes nach EH.reduce verbleibende $n$ einen Dichtezeugen besitzt.

**Lauf vom 24. Dezember 2026, 09:25 Uhr MEZ.** Schwerpunkt war das Entfernen der Frist aus Satz 12 und die gemeinsame Reichweite beider Ziele. Sätze 14 und 15 schließen die zeitliche Lücke für die Dichteabschätzung. Für den offiziellen Schritt fehlt weiterhin $W(n)$ auf der Restmenge. Eine verschwindende Dichte schließt ein einzelnes dauerhaftes Gegenbeispiel nicht aus.

**Lauf vom 24. Dezember 2026, 10:25 Uhr MEZ.** Schwerpunkt war der Übergang zu beweglichen Treffpunkten in Abschnitt 6.18. Die Sätze 16 und 17 sind in der rekursiven Form geprüft. Die Ausschlussquote steigt von rund 35,36851 % auf 50,66342 % in $H$. Die Übersetzung zum offiziellen Finset-Zähler sowie der Beweis von $W(n)$ auf der nach EJ.reduce verbleibenden Menge sind offen.

**Lauf vom 24. Dezember 2026, 11:28 Uhr MEZ.** Schwerpunkt war die Größenbedingung für zwei und drei Partnerschritte. Satz 20 entscheidet alle rein ungeraden Partnerlängen an einem gegebenen gemischten Zielpräfix. Mit neun gemischten Wörtern steigt die Ausschlussquote von rund 50,66342 % auf rund 52,1917 %. Die universelle Aussage $W(n)$ auf der Restmenge und die formale Übersetzung zum offiziellen Finset-Zähler bleiben offen.

**Lauf vom 24. Dezember 2026, 12:31 Uhr MEZ.** Schwerpunkt war der Übergang von einer festen Wortliste zu allen Partnerwegen mit einer geraden Eingabe. Satz 25 und EL.short schließen die Lücke zur Abhängigkeit von ternären Anfangsresten nach Abzug rein ungerader Wege. Die Untergrenze steigt gegenüber der alten Obergrenze um mindestens 0,229829 Prozentpunkte. Folgerung 28 bestimmt zusätzlich die Restlänge für zwei gerade Eingaben. Für den offiziellen Schritt fehlen weiterhin $W(n)$ auf der Restmenge und die formale Übersetzung zum Finset-Zähler.

**Lauf vom 24. Dezember 2026, 13:30 Uhr MEZ.** Schwerpunkt waren die formale Prüfung von Satz 27 und die Suche bei beliebig vielen geraden Eingaben. Satz 29 trennt den Dichtegewinn von Überschneidungen. Satz 31 begrenzt die Suche für (R) bei jeder Zielzeit. Offen bleiben die Zielzeit selbst, der direkte Dichtezeuge für die verbleibenden Starts und die formale Verbindung zum Finset-Zähler.

**Nächster Schritt.** Zuerst Teil 11 aus EMCanonical.lean als Ergänzung zu 3079316 melden. Für die Restmenge die maximale um die geraden Schritte bereinigte Punktzahl $100d-171e$ aller teilerfremden Vorgänger eines festen Ziels untersuchen. Für $e>0$ ist (R) genau bei $100d-171e\ge10s$ erfüllt. Für $e=0$ ist strikter Vorsprung nötig. Prüfen, wann diese Schranke entlang einer offenen Bahn erstmals erreicht wird oder vorher der Stand auf null oder darunter fällt.

[Projektmeldung und zusammenhängender Lean-Beweis](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=3046957) vom 24. Dezember 2026, Bericht 3047120 und acht Teile 3047130 bis 3047155. Die wieder zusammengesetzte Fassung wurde erneut kompiliert. Es handelt sich um einen Teilbeweis im Forschungsbereich des Projekts. Das Protokoll checks.txt gehört zur modularen Fassung.

[Projektmeldung EC](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=3049357) mit den Nummern 3049497, 3049498, 3049499 und 3049501. Die zurückgelesenen Quellen wurden erneut mit Lean geprüft. ECchecks.txt enthält die Axiomenausgabe. Der Vergleich mit der offiziellen Finset-Zählung ist inhaltlich, die formale Definition verwendet die rekursive Zählung aus Leaf.lean.

[Projektmeldung ED](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=3051965) mit den Nummern 3052174, 3052180, 3052186, 3052194 und 3052198. Die vier Quellteile wurden vom Board zurückgelesen, bytegleich verglichen und erneut mit Lean 4.19 kompiliert. Es handelt sich um einen Forschungsbeitrag, nicht um einen akzeptierten Pull Request.

[Projektmeldung EE](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=3054491) mit den Nummern 3054761, 3054763, 3054764 und 3054765. Die wieder abgerufenen Teile stimmen mit dem eigenständigen Lean-Quelltext überein und wurden erneut kompiliert.

[Projektmeldung EF](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=3057153) mit Bericht 3057465 und den sechs Quellteilen 3057470, 3057479, 3057484, 3057486, 3057489 und 3057509. Beim Rücklesen entfielen zwei Leerzeilen. Die zusammengefügte Fassung kompilierte erneut. EFchecks.txt enthält die Prüfprotokolle und Zählergebnisse. Die rekursive Zählung wurde weiterhin nicht formal mit der offiziellen Finset-Fassung identifiziert. Es wurde kein Pull Request für einen abgeschlossenen Teilschritt eingereicht.

[Projektmeldung EG](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=3059978) mit Bericht 3060393, sieben Quellteilen 3060401 bis 3060452 und Ergänzung 3060495. Die acht zurückgelesenen Teile kompilierten zusammen mit der lokalen EF-Basis. Meldung 3060638 enthält die Konstruktion aus Satz 10 mit dem separat geprüften Auswahlschritt. Meldung 3060645 benennt die Lücke. EGchecks.txt dokumentiert die Prüfungen.

[Projektmeldung EH](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=3063192) mit Bericht 3063523, Quellteilen 3063526, 3063529 und 3063542, Dichteschranke 3063599 und offener Lücke 3063602. Die drei zurückgelesenen Teile kompilierten erneut mit der lokalen EG-Basis. Die Prüfung betrifft den rekursiven Zähler. Die formale Übersetzung zum offiziellen Finset-Ausdruck bleibt offen.

[Projektmeldung EI](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=3065841) mit Bericht 3066273, Quellteilen 3066279, 3066285, 3066286, 3066287, 3066309, 3066318 und 3066348, Dichteargument 3066423 und offener Lücke 3066482. Das zurückgelesene Paket kompiliert eigenständig mit Lean 4.19.0. EIchecks.txt enthält die Axiomprüfungen und Zählergebnisse. Die rekursive Zählung ist weiterhin nicht formal mit der offiziellen Finset-Fassung identifiziert.

[Projektmeldung EJ](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=3068867) mit Bericht 3069211, Quellteilen 3069214, 3069218, 3069222 und 3069229, Dichteschranke 3069251 und offener Lücke 3069257. Die zurückgelesenen Teile 1 und 2 kompilierten mit dem öffentlichen EI-Paket, die Teile 3 und 4 mit EH. Die vier Teile wurden auch zusammen gegen die lokale Basis geprüft. EJchecks.txt enthält die Prüfprotokolle.

[Projektmeldung EK](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=3072236) mit Bericht 3072547, Quellteilen 3072551, 3072554, 3072560, 3072565 und 3072571, Erweiterung 3072681, Zählung 3072758 und offener Lücke 3072763. Die zurückgelesenen Quellen kompilierten mit den öffentlichen EJ-Teilen 3 und 4 auf der lokalen EH-Basis. EKchecks.txt dokumentiert Lean- und Python-Prüfungen. Der Ein-Nullen-Test aus Folgerung 23 wurde im nächsten Lauf in verallgemeinerter Form unter EL gemeldet.

[Projektmeldung EL](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=3076209) mit Bericht 3076441, Quellteilen 3076447, 3076468, 3076478, 3076489, 3076495 und 3076503, Dichte 3076525, offener Lücke 3076526 und Ergänzung 3076532. Alle sechs zurückgelesenen Teile kompilierten mit der lokalen EK-Basis. ELchecks.txt dokumentiert Lean- und Python-Prüfungen. Folgerung 28 wurde mit EM als Teil 1 nachgemeldet.

[Projektmeldung EM](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=3078877) mit Zusammenfassung 3079269. Zehn Quellteile wurden angenommen und zurückgelesen (3079271, 3079273, 3079276, 3079278, 3079284, 3079288, 3079300, 3079308, 3079311, 3079316). Das Limit von zwölf Beiträgen einschließlich Plan verhinderte Teil 11. Die zehn Teile kompilierten zusammen mit dem lokalen Schlussstück EMCanonical.lean. Die Grenze der Methode und die Dichteschranken wurden im Wiki gemeldet. EMchecks.txt enthält die Kontrollwerte. Die Warnungen betreffen die automatische Auswertung großer Potenzen. Lean schloss alle Beweise ohne zusätzliche Axiome.

Die Prüfungen lassen sich im entpackten Ordner unter Linux mit Lean 4.19.0 und Python 3.12 wie folgt wiederholen.

~~~sh
export LEAN_PATH="$PWD"
lean -o DX.olean DX.lean
lean -o DY.olean DY.lean
lean -o DZ.olean DZ.lean
lean -o EA.olean EA.lean
lean -o EB.olean EB.lean
lean Tree.lean
lean -o Leaf.olean Leaf.lean
lean -o EC.olean EC.lean
lean -s 65536 -o Classes.olean Classes.lean
lean -s 65536 -o ED.olean ED.lean
lean -s 65536 -o More.olean More.lean
lean -s 65536 -o EE.olean EE.lean
lean -s 65536 -o EF.olean EF.lean
lean -s 65536 -o EG.olean EG.lean
lean -s 65536 -o EGTransfer.olean EGTransfer.lean
lean -s 65536 -o EH.olean EH.lean
lean -s 65536 -o EI.olean EI.lean
lean -o EILimit.olean EILimit.lean
lean -s 65536 -o EJ.olean EJ.lean
lean -s 65536 -o EK.olean EK.lean
lean -s 65536 -o EKMix.olean EKMix.lean
lean -s 65536 -o EL.olean EL.lean
lean -s 65536 -o ELWord.olean ELWord.lean
lean -s 65536 -o ELRest.olean ELRest.lean
lean -s 65536 ELExample.lean
lean -s 65536 -o ELTwo.olean ELTwo.lean
lean -s 65536 -o EM.olean EM.lean
lean -s 65536 -o EMPath.olean EMPath.lean
lean -s 65536 -o EMBranches.olean EMBranches.lean
lean -s 65536 -o EMTable.olean EMTable.lean
lean -s 65536 -o EMSuffix.olean EMSuffix.lean
lean -s 65536 -o EMGap.olean EMGap.lean
lean -s 65536 -o EMFrontier.olean EMFrontier.lean
lean -s 65536 -o EMFinite.olean EMFinite.lean
lean -s 65536 -o EMUniform.olean EMUniform.lean
lean -s 65536 -o EMCanonical.olean EMCanonical.lean
python3 emverify.py
python3 emexperiment.py
python3 elpair.py
python3 elverify.py
python3 eltwo.py
python3 ekcheck.py
python3 ekone.py
python3 ejcount.py
python3 ejverify.py
python3 ejfilter.py
python3 ejaudit.py
python3 eicount.py
python3 eiverify.py
python3 ehfixed.py
python3 ehcheck.py
lean -s 65536 Slope.lean
lean Progression.lean
python3 egcheck.py
python3 efcheck.py
python3 eecheck.py
python3 edcheck.py
python3 check.py
python3 single.py
python3 leaf.py
python3 audit.py
python3 search.py
python3 verify.py
~~~
