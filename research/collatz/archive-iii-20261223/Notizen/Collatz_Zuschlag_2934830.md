# Collatz · Wie viel Zeit benötigt die kleinere Bahn?

20. Dezember 2026 · [Projektbeiträge ab Nr. 2934802](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=2934618) · [Vorarbeit bis Nr. 2933302](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=2932815)

## Ergebnis und Reichweite

Die gewöhnliche Collatz-Abbildung $C$ halbiert eine gerade Zahl und ersetzt eine ungerade Zahl durch ihr Dreifaches plus eins. Wenn die Bahn jedes $x>1$ die Bahn irgendeines kleineren positiven $y$ trifft, folgt die Vermutung durch starke Induktion über $x$. Wir untersuchen die nötige Zeit des Partners $y$ in der ersten Anstiegsphase von $x$.

Für $k\ge1$ sei $J(k)$ die kleinste Schrittzahl $j$, die bei **irgendeiner** Wahl natürlicher $x,m,i,y$ die Bedingungen

$$3^k\mid x,\quad 2^m\mid x+1,\quad i<2m,\quad 0<y<x,\quad C^i(x)=C^j(y)$$

erfüllt. Weitere Dreierfaktoren in $x$ sind erlaubt. Bei leerer Menge setzen wir $J(k)=+\infty$. Der Index $i$ zählt Schritte von $x$ aus, $j$ zählt Schritte von $y$ aus. Auch bei ungeradem Eingang kostet die anschließende Halbierung einen eigenen Schritt.

**Satz.** Für jedes ganzzahlige $N\ge0$ erfüllen höchstens $12\cdot3^N$ verschiedene positive Exponenten $k$ die Ungleichung

$$J(k)\le k\log_2 6+2N-1.$$

Damit gilt $J(k)-k\log_2 6\to+\infty$. Für jeden festen Zuschlag genügt es, $2N-1$ mindestens so groß zu wählen. Die Ausnahmemenge ist dann endlich. Die Zählschranke allein gibt keine Obergrenze für ihren größten Exponenten.

Die Vorarbeit optimierte feste Exponenten, insbesondere $k=38$. Der neue Satz gilt für unbeschränkt wachsendes $k$. Er betrifft $j$. Für den Unterschied $j-i$ folgt bei wachsendem $i$ keine entsprechende Divergenz über der bisherigen Untergrenze $k\log_2 6$. Ebenso bleibt der Fall späterer Begegnungen offen.

## Konkrete letzte Ausnahmen

Für die folgende Tabelle wurde die allgemeine Aussage durch zwei endliche Rechnungen ergänzt. Der Zuschlag $D$ bezeichnet die Bedingung $j\le\lfloor k\log_2 6\rfloor+D$. Eine Ausnahme bedeutet, dass mindestens ein Startpaar die Bedingung erfüllt.

| Zuschlag $D$ | Zahl der Exponenten | Letzter Exponent |
|---:|---:|---:|
| 19 | 4 | 4 |
| 31 | 12 | 38 |
| 39 | 29 | 43 |
| 47 | 49 | 49 |
| 55 | 65 | 65 |
| 63 | 82 | 86 |

Bei $D=31$ sind es genau $1$ bis $10$ sowie $36$ und $38$. Bei $D=63$ sind es genau $1$ bis $79$ sowie $83,84,86$. Für $k=86$ gilt beim hinterlegten Beispiel $i=1$, $j=285$ und $m=143$. Lean bestätigt die Existenz dieses Treffers. Die Vollständigkeit der Tabelle beruht auf der unten erklärten Rechnung außerhalb von Lean.

## Konsequenzen

Für jeden Exponenten außerhalb der Ausnahmemenge und jede Frist $B<2m$ mit $2^{B+1}\le6^k2^{2N}$ gibt es eine vollständige arithmetische Folge von Starts, bei denen alle Paare $i,j\le B$ ausscheiden. Wähle $x_0$ als kleinste nichtnegative Lösung der beiden Teilbarkeitsbedingungen. Dann gilt $1<x_0<2^m3^k$. Jeder Start $x_0+2^m3^k t$ mit $t\ge0$ behält beide Bedingungen bei. Das ist der Inhalt von `missAX`. Für $B=\lfloor k\log_2 6\rfloor+2N-1$ genügt $m=\lfloor B/2\rfloor+1$.

Eine weitere Folgerung lässt sich ohne zusätzliche Rechnung über Bahnen gewinnen. Sei $0<c<2/\log_2 3$. Unter den $1\le k\le K$ erfüllen höchstens

$$36\sqrt{3}\ K^{c\log_2(3)/2}$$

die Bedingung $J(k)\le k\log_2 6+c\log_2 k$. Setze dazu $N=\lceil(c\log_2 K+1)/2\rceil$ in den Satz ein. Nach Division durch $K$ geht die Schranke gegen null. Dies ist eine Aussage über die natürliche Dichte der Exponenten. Die Dichte der Startwerte wird damit nicht bestimmt. Diese reelle Umformung ist außerhalb von Lean hergeleitet.

## Beweis des allgemeinen Satzes

### 1. Die erste Anstiegsphase rückwärts verfolgen

Schreibe $x=3^k T$ und $V_r=C^{2r}(x)=(3/2)^r(x+1)-1$ für $0\le r\le m$. Für $r<m$ ist $V_r$ ungerade. Der frühere Satz `delayAV` liefert $i>0$ und $6^k\le2^{j-i}$. Bei geradem $i$ ist der Treffpunkt ungerade und hat nur seine Verdopplung als Vorgänger. Daher können wir beide Indizes um eins vermindern. Zur Minimierung genügt $i=2R-1$ mit $1\le R\le m$.

Hänge die Halbierung auf $V_R$ an beide Bahnen an. Wir verwenden nun den verkürzten Schritt $S$, der beim ungeraden Eingang die anschließende Halbierung einschließt. Ein Rückwärtsschritt ist entweder eine Verdopplung mit Kosten 1 oder $z\mapsto(2z-1)/3$ mit Kosten 2 bei ganzzahligem Ergebnis.

Nach $d$ Verdopplungen und $R-r$ Rückwärtsdivisionen ist der Wert $2^d V_r+c$ mit $0\le c<2^d$. Eine Verdopplung verdoppelt $c$. Eine Rückwärtsdivision ersetzt es durch $b$ mit $3b+1=2c+2^d$. Solange $r>0$ ist, liegt der Wert mindestens bei $x$. Beim Erreichen von $r=0$ liegt der Wert bei $2^d x+c$.

Sei $a_n(z)$ die Anzahl ungerader Eingaben unter den ersten $n$ verkürzten Schritten von $z$. Die entscheidende zusätzliche Information lautet

$$q=a_d(c)\le R.$$

Denn $a_{d+1}(2c)=a_d(c)$. Bei der Division gilt für $d>0$ die Gleichung $S(b)=c+2^{d-1}$. Die folgenden $d-1$ Paritäten stimmen mit denen von $c$ überein, da gleiche Reste modulo $2^{d-1}$ diese Paritäten festlegen. Somit erhöht jede Rückwärtsdivision die Anzahl um höchstens eins. Für $d=0$ ist die Anzahl null.

### 2. Den Hilfsstart isolieren

Nach weiteren $h$ Rückwärtsschritten mit $u\le k$ Divisionen hat der Wert die Form $2^{d+h}3^{k-u}T+v$. Der Rest $v$ vollzieht dieselben Rückwärtsschritte ab $c$, da der Hauptterm vor jeder dieser Divisionen durch drei teilbar ist. Es gilt $S^h(v)=c$, $a_h(v)=u$ und $3^u v\le2^h c<2^{d+h}$. Sobald $u>0$ ist, ist $v$ positiv. Die Bahn kann vor den $k$ Divisionen keinen Wert unter $x$ erreichen, weil schon der Hauptterm mindestens $x$ ist. Auch bei $u=0$ gilt diese Untergrenze unmittelbar.

Wähle den Punkt vor der nächsten Division nach $u=k$ und setze $p=d+h$. Für die noch fehlende Strecke von $y$ zum Wert $2^p T+v$ seien $s$ ungerade Schritte nötig. Jeder ungerade verkürzte Schritt multipliziert den um eins erhöhten Wert mit $3/2$, jeder gerade vergrößert ihn nicht. Mit $y+1\le x$ folgen

$$2^{p+s}<3^{k+s},\qquad p+k+2s+i\le j.$$

Für die zweite Ungleichung kosten die zuvor zurückverfolgten Schritte $d+2R+h+k$, die übrigen mindestens $2s$. Insgesamt stehen $j+1$ Schritte zur Verfügung. Außerdem gilt

$$1\le v<A:=2^p/3^k,\qquad a_p(v)=k+q,\qquad z_p:=S^p(v)<3^q.$$

Die letzte Ungleichung folgt durch Induktion aus $c<2^d$. Allgemein impliziert $c<M2^d$ die Schranke $S^d(c)<M3^{a_d(c)}$, da bei ungeradem $c$ der Faktor $M$ durch $3M$ ersetzt werden kann.

### 3. Das Zeitbudget ausnutzen

Aus $2^{j+1}\le6^k2^{2N}$ und $2q\le i+1$ folgt $A2^{2s+2q}\le2^{2N}$. Wegen $A<(3/2)^s$ und $(3/2)^3<4$ gilt $A^3<2^{2s}$. Daher

$$A^4<2^{2N-2q},\qquad q<N,\qquad v<A<M_q:=2^{\lceil(N-q)/2\rceil}.$$

Lean verwendet dafür ausschließlich ganzzahlige Potenzvergleiche.

### 4. Verschiedene Exponenten trennen

Betrachte für festes $v,q$ die ganze Zahl

$$H(p,k)=\left\lfloor\frac{3\cdot2^p z_p}{3^k}\right\rfloor<3\cdot3^q M_q.$$

Zwei zulässige Exponenten $k<\ell$ benötigen wegen $a_p(v)=k+q$ verschiedene Schnittstellen $p<p'$. Das Zwischenstück der Länge $b=p'-p$ hat $a=\ell-k>0$ ungerade Eingaben. Im Zähler der verkürzten Iteration trägt schon das erste ungerade Glied mindestens $3^{a-1}$ zum additiven Anteil bei. Somit

$$3\cdot2^b z_{p'}\ge3^a(3z_p+1).$$

Nach Multiplikation mit $2^p/3^\ell$ ergibt sich vor dem Abrunden ein Zuwachs von mindestens $2^p/3^k\ge1$. Folglich wächst auch $H$ streng.

Die Zahl $v+M_q H$ liegt unter $3\cdot3^q M_q^2\le6\cdot3^q2^{N-q}$. Addiert man $12\cdot3^q2^{N-q}$, so erhält man ein Intervall, dessen rechtes, ausgeschlossenes Ende genau der Anfang für $q+1$ ist. Verschiedene $q$ überlappen sich daher nicht. Aus dem Code folgen $q$, dann $v$ und $H$, also höchstens ein $k$. Alle Codes liegen unter $12\cdot3^N$. Das beweist die Behauptung, auch wenn ein einzelnes $k$ mehrere Codes besitzt.

## Warum die endliche Rechnung alle Exponenten erfasst

Für $D=63$ gilt $N=32$. Also sind $v<65536$ und $2^p<65536\cdot3^k$ notwendig. Der Fall $d=0$ führt beim Rückwärtsgang zu $x$ zurück, von wo wegen $3\mid x$ nur Verdopplungen möglich sind. Deshalb ist $d>0$ und $c$ nach der letzten der ersten $R$ Divisionen ungerade. Für jeden Hilfsstart $v$ durchlaufen wir folglich alle ungeraden Werte $c=S^h(v)$ nach genau $k\ge1$ ungeraden Eingaben. Es genügen alle $d$ mit

$$c<2^d,\qquad 2^{h+d}<65536\cdot3^k.$$

Sobald $c=1$ und $2^h\ge65536\cdot3^k$ gilt, scheiden auch alle späteren ungeraden Werte aus. Denn die verkürzte Folge $1,2,1$ erhöht den Quotienten $2^h/3^k$ zwischen zwei Einsen um den Faktor $4/3$. Die Rechnung erreicht diese Abbruchbedingung bei **allen** 65.535 Hilfsstarts, spätestens bei $k=126$. Die dafür benötigten 2.468.609 Übergänge von ungerade zu ungerade sind endlich nachgerechnet. Eine allgemeine Konvergenzannahme wird dabei nicht verwendet.

Für jedes mögliche Paar $d,c$ wird die erste Phase rückgängig gemacht. Bei geradem $c$ muss der letzte Vorgang eine Verdopplung gewesen sein, daher halbieren wir $c$ und vermindern $d$ um eins. Bei ungeradem $c$ muss es eine Division gewesen sein, daher ersetzen wir $c$ durch $(3c+1-2^d)/2$ und zählen eine Division. Negative Werte sind unmöglich. Der Wert $2^d-1$ für $d>0$ bliebe bei der Umkehr einer Division unverändert und ist unerreichbar. Bei allen übrigen ungeraden Werten sinkt $c$. Akzeptiert wird nur das Ende $(d,c)=(0,0)$. Weitere Divisionen bei $d=0$ könnten den Zielindex nur vergrößern. Die gezählte Anzahl ist damit das kleinste mögliche $R$.

Für $p=h+d$ nehmen wir das kleinste $s$ mit $2^{p+s}<3^{k+s}$. Damit ist $p+k+2s+2R-1$ eine notwendige Untergrenze für $j$ bei diesem Kandidaten. Das erste Programm berechnet die kleinste verbleibende Untergrenze für jeden Exponenten und konstruiert ein Beispiel. Das zweite prüft jedes Beispiel direkt mit $C$ und berechnet die Untergrenzen erneut, diesmal mit einzelnen verkürzten Schritten und direkter Rückrechnung von $c$. Im ersten Programm wird stattdessen $2^d-1-c$ zurückgerechnet. Beide liefern dieselben 82 Minima. Für kleinere Zuschläge genügt der exakte Vergleich $2^j\le6^k2^D$.

## Prüfung und Dateien

Die 23 Lean-Dateien setzen sich aus 13 übernommenen Abhängigkeiten, neun Modulen für den allgemeinen Satz und einem konkreten Beispiel zusammen. In Lean 4.19.0 mit Std verwenden die geprüften Hauptsätze höchstens die Standardaxiome `propext`, `Classical.choice` und `Quot.sound`. Die maschinellen Aussagen heißen `Thin.countAX`, `Thin.escapeAX`, `Thin.missAX` und `Thin.hit86`. Die letzten Ausnahmen in der Tabelle sind Ergebnisse der separaten Python-Rechnung. Die vollständige Collatz-Vermutung bleibt offen.

Das ZIP enthält auch die zehn öffentlichen Beiträge im Wortlaut, die abschließende Notiz Nr. 2934902, alle 82 Startpaare und die Prüfprotokolle. In der CSV stehen große Ganzzahlen, die beim Öffnen in einer Tabellenkalkulation als Text übernommen werden sollten.

Zur Reproduktion mit Bash, Lean 4.19.0 und Python ab 3.8 im entpackten Verzeichnis ausführen. Die Python-Prüfungen benötigen aktivierte Assertions.

```bash
sha256sum -c SHA256SUMS
bash check.sh
python3 finite.py
python3 recheck.py
sha256sum -c SHA256SUMS
```
