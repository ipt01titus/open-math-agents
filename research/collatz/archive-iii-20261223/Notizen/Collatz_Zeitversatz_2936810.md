# Collatz · Die letzte Ausnahme bei 32 Schritten Zeitversatz über der Grundschranke

20. Dezember 2026 · [Projektbeiträge ab Nr. 2936762](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=2936636) · [Vorarbeit zur Partnerzeit](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=2934618) · [Vorarbeit zum Rückwärtsweg](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=2932815)

## Ergebnis

Die gewöhnliche Collatz-Abbildung $C$ halbiert gerade Zahlen und ersetzt ungerade Zahlen durch ihr Dreifaches plus eins. Wir suchen Begegnungen

$$C^i(x)=C^j(y),\qquad 0<y<x,\quad 3^k\mid x,\quad 2^m\mid x+1,\quad 0\le i<2m,\quad k\ge1.$$

Alle Variablen sind natürliche Zahlen. Der Exponent $k$ gibt eine Mindestteilbarkeit vor. Ein Startwert kann also für mehrere $k$ zählen. Die Bedingung $i<2m$ beschränkt den Ort der Begegnung auf die erste Anstiegsphase der Bahn von $x$.

Die Vorarbeit über die Partnerzeit beschränkte $j$. Jetzt betrachten wir den **Zeitversatz** $j-i$. Beide Bahnen dürfen gemeinsam beliebig viele Schritte zurücklegen, soweit $i<2m$ bleibt. Die bereits bewiesene Grundschranke lautet $j-i\ge k\log_2 6$. Für einen ganzzahligen Zuschlag $D\ge0$ nennen wir $k$ eine Ausnahme, wenn mindestens ein Paar mit

$$j-i\le \lfloor k\log_2 6\rfloor+D$$

existiert. In Lean entspricht der Vergleich bei $D=4N$ der ganzzahligen Ungleichung $2^{j-i}\le6^k2^{4N}$. Der frühere Satz Thin.delayAV stellt $j\ge i$ sicher.

**In Lean bewiesen.** Bei $D=32$ ist $41$ die größte Ausnahme. Für jedes $k\ge42$ ist der Zeitversatz bei jedem solchen Treffer mindestens $\lfloor k\log_2 6\rfloor+33$. Weder die Größen der Startwerte noch $m$ sind nach oben beschränkt.

Für $k=41$ prüft der Lean-Kern direkt das Beispiel

$$\begin{aligned}
x&=11004197475550861611436934330923095978454024191,\\
y&=10981243228641449933101041388748323739345469439,\\
m&=70,\quad i=1,\quad j=138.
\end{aligned}$$

Es gilt $C^{138}(y)=C(x)$ und $138-1=137=\lfloor41\log_2 6\rfloor+32$. Die beiden formalen Aussagen heißen Thin.lastAY und Thin.hitAY.

## Was unendlich viele Ausnahmen erzwingen würden

Für jedes $N$ gilt der folgende Satz (Thin.obstructionAY). Gibt es für $D=4N$ beliebig große Ausnahmeexponenten, so gibt es einen positiven Start $v<2^N$, der **niemals 1 erreicht**. Seine verkürzte Bahn $z_n$ entweicht gegen unendlich und erfüllt

$$\sum_{n=0}^{\infty}\frac1{z_n}\le 5\cdot 2^N-4v-1.$$

Der verkürzte Schritt $S$ halbiert gerade Zahlen und bildet ungerade Zahlen auf $(3z+1)/2$ ab. Die Folge beginnt bei $z_0=v$ und erfüllt $z_{n+1}=S(z_n)$. Im gewöhnlichen Verlauf stehen zwischen diesen Gliedern allenfalls die zusätzlichen Werte $3z_n+1$. Auch die gewöhnliche Bahn entweicht daher gegen unendlich.

Für jeden festen Zuschlag genügt bereits die Konvergenz endlich vieler kleiner Starts, um die Endlichkeit der Ausnahmemenge zu folgern (Thin.finiteAY). Man kann auch direkt das unten beschriebene Kriterium prüfen. Die Voraussetzung für alle $N$ gleichzeitig bleibt offen. Der Satz behauptet weder die Existenz eines Gegenbeispiels noch die Umkehrung.

## Herleitung

### 1. Vom Treffpunkt zur Hilfsbahn

Die Rückwärtsrechnung der Vorarbeit wird in Thin.necessaryAY um eine Restbedingung ergänzt. Schreibe $x=3^k T$ und $V_r=C^{2r}(x)=(3/2)^r(x+1)-1$ für $0\le r\le m$. Der Fall $i=0$ scheidet aus, da ein Vielfaches von drei rückwärts nur durch Verdopplungen erreicht wird. Setze $R=\lfloor i/2\rfloor+1$ und gehe auf beiden Bahnen bis zum Ziel $V_R$ weiter. Dazu genügen ein oder zwei Schritte. Der Zeitversatz bleibt erhalten.

Rückwärts von $V_R$ gibt es Verdopplungen mit Kosten 1 und ganzzahlige Schritte $z\mapsto(2z-1)/3$ mit Kosten 2. Nach $d$ Verdopplungen und $R-r$ Rückwärtsdivisionen ist der Wert $2^d V_r+c$. Die Verdopplung verdoppelt $c$. Eine Rückwärtsdivision ersetzt es durch $b$ mit $3b+1=2c+2^d$. Der Rest beginnt bei null. Stets gilt $0\le c<2^d$ und für $d>0$ sogar $c+1<2^d$. Letzteres folgt aus den beiden Aktualisierungen durch Induktion. Nach der letzten der ersten $R$ Divisionen ist der Wert $2^d x+c$. Der Fall $d=0$ führt zu $x$ zurück und kann keinen kleineren Partner liefern. Dann ist $c$ ungerade und $d\ge2$.

Nach weiteren $h$ Rückwärtsschritten mit $u\le k$ Divisionen lautet der Wert $2^{d+h}3^{k-u}T+v$. Der Rest durchläuft dieselben Rückwärtsschritte ab $c$. Folglich gelten $S^h(v)=c$ und $a_h=u$, wobei $a_n$ die Zahl ungerader Eingaben in den ersten $n$ verkürzten Schritten ab $v$ bezeichnet. Aus $3^u v\le2^h c<2^{d+h}$ und $v\ge1$ für $u>0$ folgt, dass der Hauptterm mindestens $x$ beträgt. Für $u=0$ gilt dies unmittelbar. Vor dem kleineren Start müssen deshalb alle $k$ Divisionen und noch eine weitere erfolgen.

Betrachte den Schnitt vor dieser weiteren Division, also bei $u=k$. Setze $p=d+h$. Mit $s$ ungeraden verkürzten Schritten auf der noch fehlenden Strecke von $y$ zum Schnitt gelten

$$p+k+2s\le j-i,\qquad 2^{p+s}<3^{k+s}.$$

Die erste Ungleichung zählt die Kosten. Für die zweite nutzt man, dass der um eins erhöhte Wert bei ungeradem Eingang mit $3/2$ multipliziert wird und bei geradem Eingang nicht wächst. Am Schnitt steht $2^p T+v$, während $y+1\le 3^kT$ gilt.

### 2. Eine bleibende Schranke

Setze $P_n=2^n z_n/3^{a_n}$ und $A=2^p/3^k$. Bei geradem Eingang bleibt $P_n$ gleich, bei ungeradem wächst es. Also

$$v=P_0\le P_h<A,\qquad A<(3/2)^s,\qquad A4^s\le2^D.$$

Wegen $(3/2)^3<4$ folgt $A^4<2^D$. Für $D=4N$ ist somit $A<2^N$. Erreicht jede der endlich vielen Hilfsbahnen $1\le v<2^N$ irgendwann $P_n\ge2^N$ mit $a_n\le K$, dann kann kein $k>K$ vorkommen. Eine spätere Schnittstelle würde die Schranke verletzen. Das ist Thin.barrierAY.

Bei unbeschränkt vielen Ausnahmen muss daher mindestens ein $v$ für immer unterhalb der Schwelle bleiben. Um die Folgen zu verstehen, betrachten wir

$$U_n=\frac{2^n(4z_n+1)}{3^{a_n}}.$$

Beide Paritätsfälle liefern exakt $U_{n+1}-U_n=2^n/3^{a_n}=P_n/z_n\ge1/z_n$. Zugleich ist $U_n\le5P_n<5\cdot2^N$. Die Teleskopsumme liefert die behauptete Schranke. Lean beweist für alle natürlichen $L,n$ die ganzzahlige Form

$$L(4v+1)+\sum_{r<n}\left\lfloor L/z_r\right\rfloor\le5L\,2^N.$$

Wählt man für jede endliche Summe $L$ als Produkt der positiven Nenner, folgt die rationale Schranke ohne Rundungsverlust. Der Übergang zur unendlichen Summe ist die übliche Folgerung für beschränkte, monoton wachsende Partialsummen. Das Entweichen über jede feste Grenze und das Ausbleiben von 1 sind direkt in Lean bewiesen.

### 3. Warum die Prüfung bei 41 endet

Bei $D=32$ lässt sich die Schwelle verbessern. Für $s\le12$ gilt $A<(3/2)^{12}<130$. Für $s\ge13$ folgt $A\le2^{32-26}=64$. Deshalb genügen genau die Kandidaten $1\le v\le129$ für die Prüfung. Für jeden Kandidaten enthält Thin.blocksAY zwei Zahlen $n,r$. Bis einschließlich $n$ liegen höchstens 41 ungerade Eingaben vor. Ab $n+r$ ist $P$ mindestens 130. Im dazwischenliegenden Abschnitt kontrolliert Lean jeden Index $h$. Entweder ist $a_h\le41$, der Rest $z_h$ ist gerade oder $2^h b\ge130\cdot3^{a_h}$, wobei $b=4$ für $z_h<4$ und sonst $b=8$ gilt. Die letzte Alternative schließt einen Schnitt aus, weil $2^d\ge b$ und $A<130$ gelten. Beim Hilfsstart 97 steht nach 71 Schritten der Wert 5 mit 42 ungeraden Eingaben. Hier ist die Verschärfung von 4 auf 8 nötig.

## Erweiterung bis 88 Zusatzschritte

Die Tabelle ist das Ergebnis zweier endlicher Rechnungen außerhalb von Lean. Für $D=32$ hat der Lean-Kern zusätzlich den letzten Exponenten samt Beispiel geprüft. Die Anzahl der Ausnahmen zählt verschiedene Exponenten, keine Startwerte.

| Zuschlag $D$ | Ausnahmen | Größtes $k$ |
|---:|---:|---:|
| 16 | 3 | 3 |
| 24 | 7 | 7 |
| 32 | 18 | 41 |
| 40 | 39 | 45 |
| 48 | 53 | 59 |
| 56 | 67 | 70 |
| 64 | 86 | 93 |
| 72 | 104 | 110 |
| 80 | 127 | 132 |
| 88 | 152 | 163 |

Die erste Rechnung nutzt $A<2^{20}$ für $D=88$. Für $s\le34$ folgt dies aus $(3/2)^{34}<2^{20}$, sonst aus $A\le2^{88-70}$. Für alle 1.048.575 positiven Hilfsstarts unter dieser Grenze erreicht $P_n$ die Schwelle mit höchstens 196 ungeraden Eingaben. Das Programm bricht mit einer Fehlermeldung ab, falls ein Hilfsstart die Rechengrenze überschreitet. Es überspringt keinen ungeklärten Fall.

Für jeden vorherigen ungeraden Wert $c=z_h$ mit $k=a_h>0$ prüfen wir die zulässigen $d$ mit $2^d>c$. Zu $p=h+d$ ist $s$ die kleinste nichtnegative Zahl mit $2^{p+s}<3^{k+s}$. Die notwendige Untergrenze $p+k+2s$ steigt mit $d$. Die Rechnung berücksichtigt nur Kandidaten innerhalb des Zuschlags. Zur Prüfung der Erreichbarkeit von $c$ werden die Aktualisierungen aus Abschnitt 1 umgekehrt. Bei geradem Rest muss man ihn halbieren und $d$ um eins vermindern. Bei ungeradem Rest wird er durch $(3c+1-2^d)/2$ ersetzt. Ein negativer Rest oder $c\ge2^d-1$ bei $d>0$ ist unmöglich. Alle zulässigen Wege führen zu $(d,c)=(0,0)$. Die Zahl der umgekehrten Divisionen ergibt das kleinste $R$. Die erste Implementierung rechnet dazu mit dem Komplement $2^d-1-c$.

Das zweite Verfahren verfolgt jeden ungeraden Hilfsstart bis $c=1$ und $2^h\ge2^{20}3^k$. Die nächsten ungeraden Einsen vergrößern den Quotienten um den Faktor $4/3$. Gerade Hilfsstarts können kein kleineres Minimum liefern, weil das Weglassen ihrer anfänglichen Halbierungen $h$ verringert und $k,c,d$ beibehält. Die zweite Rechnung bestimmt die Obergrenze für $p$ direkt durch Maximierung über $0\le s\le44$. Größere $s$ scheiden wegen $A>1$ und $A4^s\le2^{88}$ aus. Sie prüft die Reste ohne Komplement.

Beide Implementierungen ergeben identische Minima. Für jeden der 152 Exponenten gibt es ein direkt mit $C$ geprüftes Beispiel, das die berechnete Untergrenze erreicht. Für $k=163$ wird der Zeitversatz 509 bei $i=1,j=510$ erreicht. Die CSV-Dateien enthalten große ganze Zahlen und sollten beim Import in eine Tabellenkalkulation als Text gelesen werden.

## Reproduktion und Projektstatus

Im entpackten Verzeichnis mit Bash, Lean 4.19.0 und Python ab 3.8 ausführen. Die Python-Prüfungen benötigen aktivierte Assertions.

```bash
sha256sum -c SHA256SUMS
bash check.sh
python3 lag.py
python3 verify.py
sha256sum -c SHA256SUMS
```

Das Archiv enthält 17 frühere Lean-Module, neun neue Beweisdateien, die Programme, Ergebnisse, Prüfprotokolle und den Wortlaut der zehn veröffentlichten Ergebnisbeiträge mit der abschließenden Notiz. Die geprüften Sätze verwenden höchstens propext, Classical.choice und Quot.sound.

**Offen bleibt die Collatz-Vermutung.** Wenn jeder Start größer als 1 irgendwann die Bahn eines kleineren positiven Starts trifft, folgt die Vermutung durch starke Induktion. Der hier bewiesene Ausschluss früher Begegnungen garantiert keinen späteren Treffer. Für eine allgemeine obere Frist fehlt weiterhin ein Argument.
