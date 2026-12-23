# Wie lange kann eine Collatz-Bahn allen kleineren Startwerten ausweichen?

**Forschungsnotiz CV · 22. Dezember 2026 · Left to Solve, ab Beitrag #2997910**

Für jede feste Zahl $c<2$ mit $c>0$ und jedes noch so große feste $K>0$ gibt es in jedem hinreichend großen Zweierblock exponentiell viele Startwerte $x$, deren Bahn in den ersten $c\log_2 x$ Schritten **keinen** Wert erreicht, den eine kleinere positive Zahl in höchstens $K\log_2 x$ Schritten erreicht. Die beiden Bahnen dürfen unterschiedlich lange laufen. Auch ein Abstieg unter $x$ würde als Treffer zählen.

Das Ergebnis schränkt mögliche Beweise über kurze Treffzeiten ein. Es lässt offen, ob jede Bahn später die 1 erreicht. Die Argumentation ist schriftlich ausgearbeitet. Einzelne arithmetische Schritte sind in Lean geprüft. Eine unabhängige Begutachtung des gesamten Arguments steht aus.

## 1. Was genau gezählt wird

Es gilt $C(z)=z/2$ für gerade $z$ und $C(z)=3z+1$ für ungerade $z$. Ein Treffer mit Fristen $H,J$ bedeutet

$$
\exists\,0<y<x,\quad 0\le i\le H,\quad 0\le j\le J,\qquad C^i(x)=C^j(y).
$$

Exponenten bezeichnen Iterationen einschließlich der Identität für null Schritte. Bei einem Abstieg setzt man $j=0$. Ließe sich ein solcher Treffer für jedes $x>1$ garantieren, folgte die Vermutung durch starke Induktion über $x$.

**Satz.** Seien $n,m,H,J$ positive ganze Zahlen, $W=n-m$ und $M=2^W$. In $[2^n,2^{n+1})$ betrachten wir nur $x$ mit $2^m\mid x+1$. Das sind genau $x=2^m w-1$ für $M<w\le 2M$. Für feste $\varepsilon,K>0$ gelte

$$
\min(m,W,H,J)\ge\varepsilon n,\qquad H<2m,\qquad J\le Kn.
$$

Der Anteil der Treffer unter diesen $M$ Zahlen ist $\delta+O(2^{-\gamma n})$ für ein $\gamma>0$, das nur von den festen Parametern abhängt. Die Konstante $\delta$ wird in Abschnitt 3 definiert. Es gilt

$$
\frac{559156859}{1162261467}\le\delta<0{,}490625.
$$

Die allgemeine Aussage liefert keine berechenbare Einsatzschwelle aus diesem Beweis. Abschnitt 5 behandelt einen konkreten Block unabhängig davon.

Für die einleitende Folgerung wähle man $c/2<\alpha<1$, $m=\lfloor\alpha n\rfloor$, $H=\lceil c(n+1)\rceil$ und $J=\lceil K(n+1)\rceil$. Die Konstanten in den Voraussetzungen lassen sich passend wählen. Schließlich bleiben mehr als $50{,}9375\,\%$ der ausgewählten Zahlen ohne Treffer. Die ausgewählte Klasse macht selbst nur den Anteil $2^{-m}$ des Blocks aus. Für die kleinste gemeinsame Frist $B(x)=\min\max(i,j)$ über alle Treffer, mit $\min\varnothing=\infty$, folgt

$$
\limsup_{x\to\infty}\frac{B(x)}{\log_2 x}\ge 2.
$$

Ob der Faktor 2 selbst genügt, bleibt offen.

## 2. Aus einem Treffer folgt eine enge Ungleichung

Für einen erfolgreichen Index $i$ wähle man das kleinste mögliche $j$ unter allen Partnern. Nach dem Start $y$ liegen sämtliche Werte bis zum Treffen bei mindestens $x$, sonst könnte man mit kleinerem $j$ neu starten. Für $0\le t\le m$ gilt

$$
C^{2t}(x)=V_t=(3/2)^t(x+1)-1.
$$

Denn für $t<m$ ist $V_t$ ungerade. Insbesondere liegt vor dem Ende dieses Anstiegs kein Wert unter $x$. Setze $r=\lfloor i/2\rfloor+1\le m$ und verlängere beide Bahnen um $2r-i$ Schritte bis $V_r$. Auch die hinzugefügten Werte sind mindestens $x$. Der letzte Schritt ist eine Halbierung.

Fasse jeden ungeraden Schritt mit seiner folgenden Halbierung zusammen. Rückwärts von $V_r$ stehen die Operationen $z\mapsto 2z$ und $z\mapsto(2z-1)/3$ zur Wahl. Die zweite ist nur bei Ganzzahligkeit erlaubt und kostet zwei gewöhnliche Schritte. Wir nennen sie im Folgenden Division. Nach $d$ Verdopplungen und $r-t$ Divisionen, solange $t\ge0$, lautet der Wert

$$
2^d V_t+b,\qquad 0\le b<2^d.
$$

Der Versatz beginnt bei null und wird zu $2b$ bzw. $(2b+2^d-1)/3$. Daher kann $y<x$ erst nach allen $r$ Divisionen erreicht werden. Genau nach der letzten dieser Divisionen liegt ein Ausdruck $2^d x+b$ vor.

**Zulässige Paare $(d,b)$.** Mit $a=2^d-1-b$ beginnen wir bei $(d,a)=(0,0)$. Die Operationen sind $(d+1,2a+1)$ und $(d,2a/3)$, letztere bei $3\mid a$. Das Paar muss nach einer Division vorliegen. Diese Regel hängt nicht von $x$ ab. Bei $d>0$ ist $b$ ungerade. Für $d=1$ gibt es kein Paar. Anfangsdivisionen bei null kann man streichen. Nach der ersten Verdopplung bleibt $a$ positiv, jede weitere Verdopplung multipliziert es höchstens mit 3 und jede Division mit $2/3$. Wegen $(3/2)^3>3$ genügen für jedes erreichbare Paar mit $d>0$ höchstens $3d$ Divisionen. Für $(0,0)$ genügt eine.

Nun gehe man weiter rückwärts in der Form $z=(2^p x+b)/3^q$, beginnend mit $p=d,q=0$. Jede Operation erhöht $p$ um eins und verdoppelt $b$. Bei Division subtrahiert man zusätzlich das alte $3^q$ von diesem verdoppelten Wert und erhöht $q$ um eins. Am Ende ist $p+q=j-i$, denn die ersten $r$ Divisionen kosten zusammen $2r$ Schritte. Stets gilt $q\le p$.

Der Fehler $x+1-3^q z/2^p$ beginnt zwischen null und eins. Beim Verdoppeln bleibt er gleich. Bei Division wächst er um $3^q/2^{p+1}\le1$, da vor der Operation $z\ge x$ und $3^qz\le2^p(x+1)$. Am Ende folgt

$$
0\le2^p(x+1)-3^q y\le(p+1)2^p.
$$

Für $x\ge2(J+1)$ folgt aus $y<x$ die Schranke $2^p\le2\cdot3^q$. Wegen $j>0$ ist $y$ ungerade und $3y+1\ge x$, also $y\ge(x+1)/4$ für $x\ge7$. Damit erhalten wir mit $E=2(J+1)$

$$
\boxed{0\le 2^{m+p}w-3^q y\le E3^q,\qquad 1/4\le 2^p/3^q\le 2.}
$$

## 3. Kleine Exponenten und die Konstante $\delta$

Starte mit einem zulässigen Paar und stoppe beim **ersten** Überschreiten $3^q>2^p$. Ein solcher Weg legt genau eine Restklasse $2^p x+b\equiv0\pmod{3^q}$ fest. Die letzte Kongruenz impliziert rückwärts alle vorigen, denn 2 ist modulo jeder Dreierpotenz invertierbar. Der Anteil der Vereinigung aller dieser Klassen im Raum der 3-adischen ganzen Zahlen ist $\delta$. Äquivalent bildet man für $q\le Q_0$ den Anteil der Vereinigung modulo $3^{Q_0}$ und nimmt den monotonen Grenzwert.

Setze $h=\lfloor\min(m,W,H,J)/64\rfloor$ und $Q_0=2h$. Für große $n$ ist $x/(1+3^{Q_0})>J+1$. Endet ein Treffer mit $q\le Q_0$, so muss es eine Überschreitung gegeben haben. Sonst wäre $2^p>3^q$, da $p=q=0$ nicht unter $x$ führt. Dann wäre

$$
(1-3^q/2^p)x\ge x/(1+3^q)>J+1,
$$

im Widerspruch zur Fehlerschranke aus Abschnitt 2.

Umgekehrt garantiert jede solche Klasse bis $Q_0$ einen Treffer. Aus $d\le p<2q$ kann man das Anfangspaar mit $r\le3d$ bzw. $r=1$ realisieren. Es gilt $2r+p+q\le30h$, also passen beide Zeiten in die Fristen und $r\le m$. Die Kongruenzen garantieren positive ganzzahlige Rückwärtsschritte. Der Endwert erfüllt $y\le2^p(x+1)/3^q<x$, weil $2^p<x$ und $3^q-2^p\ge1$. In den $M$ aufeinanderfolgenden Werten von $w$ beträgt der Rundungsfehler im Anteil höchstens $3^{Q_0}/M$, da $2^m$ modulo $3^{Q_0}$ invertierbar ist.

**Kontrolle des Restes.** Gewichte einen Weg mit $0{,}391^{p-q}\,0{,}609^q$. Die Summe der Anfangsgewichte ist kleiner als 3, denn für $d>0$ gibt es höchstens $2^{d-1}$ Versätze. Verzweigung erhält das Gewicht. Beim ersten Überschreiten gilt $p-q<0{,}585q$. Deshalb ist der einzelne Anteil $3^{-q}$ höchstens das Gewicht mal $\rho^q$, mit

$$
\rho=\frac{1}{3\cdot0{,}609\cdot0{,}391^{0{,}585}}<1.
$$

Die endlichen Vergleiche stehen in `constants.py`. Da an der ersten Überschreitung gestoppt wird, ist der nicht berücksichtigte Anteil höchstens $3\rho^{Q_0}$. Auch der Rundungsfehler fällt exponentiell in $n$.

Schon ohne Rechner liefert das alternative Gewicht $3^q/4^p$ die Schranke $\delta\le5/6$. Es bleibt bei Verzweigung in der Summe erhalten und dominiert beim Überschreiten $3^{-q}$. Vom Paar $(0,0)$ kostet eine sofortige Division den Anteil $1/3$, der Zweig über Verdopplung höchstens $1/4$. Alle Paare für $d\ge2$ kosten höchstens $\sum_{d\ge2}2^{d-1}/4^d=1/4$.

Für die genauere Schranke aus der früheren Arbeit AV zählen zwei Programme die Vereinigung für $d\le16,p\le30$. Eines verfolgt die Restklassen, das andere berechnet die Zähler und sortiert Intervalle nach umgekehrten ternären Ziffern. Beide erhalten $559156859/1162261467$. Für $d>16$ kostet der Rest höchstens $2^{-17}$. Für kleinere $d$ zählt `av/cert.py` die weiteren ersten Überschreitungen bis $p=512$ mit Vielfachheiten und schätzt die dann lebenden Wege durch das Gewicht $3^q/4^p$ ab. Die Summe mit dem ersten Anteil liegt unter $0{,}490625$.

## 4. Große Exponenten und der Teilraumsatz

Nun sei der endgültige Exponent $q>Q_0$. Die ersten $h$ Schritte der verkürzten Abbildung $T$ mit $T(z)=z/2$ für gerade und $T(z)=(3z+1)/2$ für ungerade Zahlen passen wegen $j\ge p+q\ge2q$ in die Partnerbahn. Nach jedem davon ist die Bahn mindestens bei $x$. Bei $o$ ungeraden Eingaben ergibt die Multiplikation der Schrittverhältnisse

$$
x\le T^h(y)\le y\frac{3^o}{2^h}
\left(1+\frac{1}{3y}\right)^h\le 2y\frac{3^o}{2^h}.
$$

Die letzte Ungleichung folgt für $x\ge8h$ aus $y\ge(x+1)/4$. Wegen $3^5<2^8$ folgt für großes $h$ zwingend $o>5h/8$. Jede Paritätsfolge der Länge $h$ entspricht genau einer Klasse modulo $2^h$. Tatsächlich erhält die Addition von $2^s$ die ersten $s$ Paritäten und verändert den Wert nach $s$ Schritten um eine ungerade Dreierpotenz. Die nächste Parität kippt also. Höchstens

$$
S_h=\sum_{k>5h/8}\binom hk\le 2^{0{,}96h}
$$

Klassen kommen infrage. Für die Schranke gewichte man jede ungerade Stelle mit $5/8$ und jede gerade mit $3/8$. Das Gewicht jeder fraglichen Folge beträgt mindestens $((5/8)^5(3/8)^3)^{h/8}>2^{-0{,}96h}$, alle Folgen zusammen haben Gewicht eins.

Fixiere $p,q$. Teile die $w$ in Blöcke der Länge $U=2^{\lfloor0{,}98h\rfloor}$, die $M$ teilt. Gäbe es zwei verschiedene Werte in einem Block mit Partnern derselben Klasse modulo $2^h$, dann sei $d$ die positive Differenz der $w$ und $2^h t$ die entsprechende Partnerdifferenz. Aus der eingerahmten Ungleichung folgt für $a=m+p-h$

$$
0<|X-Y|\le E3^q/2^h,\qquad X=2^a d,\quad Y=3^q t.
$$

Hier ist $t>0$ wegen $2^{m+p}>E3^q$. Gleichheit $X=Y$ ist ausgeschlossen, da $0<d<U<3^q$ und $2^a$ zu $3^q$ teilerfremd ist.

Wir verwenden [Schlickeweis p-adischen Teilraumsatz in der Darstellung von Evertse, Satz 1.1](https://pub.math.leidenuniv.nl/~evertsejh/dio2011-padicsubspace.pdf#page=1). An der reellen Stelle nehmen wir die Formen $X,X-Y$, an den Stellen 2 und 3 jeweils $X,Y$. Die beiden Formen sind an jeder Stelle linear unabhängig. Das Produkt aller sechs Beträge ist höchstens

$$
X|X-Y|\,2^{-a}3^{-q}\le dE2^{-h}\le E2^{-0{,}02h}.
$$

Teilt man durch den größten gemeinsamen Teiler $g$ der beiden Koordinaten, wird das Produkt mit $(g|g|_2|g|_3)^{-2}\le1$ multipliziert. Die Höhe, also das Maximum der Beträge der reduzierten Koordinaten, ist höchstens $2^{O_K(n)}$, denn $X\le2^{m+p}$ und

$$
0<|1-Y/X|\le 4E/2^m.
$$

Da $h$ mindestens linear wächst und $E=O_K(n)$, unterschreitet das Produkt für alle hinreichend großen $n$ die Höhe hoch $-\eta$ für ein festes $\eta>0$. Der Teilraumsatz beschränkt die primitiven Paare damit auf endlich viele Geraden durch den Ursprung. Deren mögliche Steigungen bilden eine endliche Menge. Das Verhältnis $Y/X$ nähert sich aber gleichmäßig der 1 und ist nie gleich 1. Für große $n$ sind solche Paare folglich unmöglich.

Je Block und Exponentenpaar sind daher höchstens $S_h$ verschiedene Startwerte möglich. Über alle Paare beträgt der Anteil höchstens $(J+1)^2 S_h/U$ und fällt exponentiell. Zusammen mit Abschnitt 3 beweist das den Satz.

## 5. Ein expliziter Block ohne Einsatzschwelle

Wir wählen $n=50\,000$, $m=47\,502$, $W=2\,498$, $H=95\,003$ und $J=100\,000$. Die ausgewählten Zahlen haben genau 50.001 Binärstellen. Hier brauchen wir nur eine obere Schranke für die Trefferzahl. Wir dürfen daher $h=1536$, $Q_0=1540$ und $U=2^{1490}$ setzen. Für kleine Exponenten gilt weiter $x/(1+3^{Q_0})>J+1$. Für die großen gelten $q>h$ und $2\cdot3^{5h/8}<2^h$.

Für $Q=3^q$ setze $p_0=\lfloor\log_2 Q\rfloor-2$. Wegen $1/4\le 2^p/Q\le2$ genügt $p_0\le p\le p_0+3$. Die Bedingungen $q>1540$ und $p_0+q\le J$ lassen genau 37.146 Exponenten zu, von 1541 bis 38.686. Setze $A=2^{m+p_0-h}$ und nimm den Faktor $2^{p-p_0}$ in die Differenz $d$ auf. Zwei Treffer wie in Abschnitt 4 würden damit

$$
|dA-tQ|\le EQ/2^h,\qquad 0<d\le D=8U
$$

erzwingen. Für jeden Exponenten findet `finite.cpp` über einen Kettenbruch teilerfremde Zahlen $u,v$ und prüft direkt mit ganzen Zahlen

$$
v>D,\qquad 2D|vA-uQ|\le Q,\qquad 2vE<2^h.
$$

Die Art der Suche ist für die Gültigkeit unerheblich. Weil $v$ die Zahl $d$ nicht teilt, ist $ud-vt\ne0$. Das liefert den Widerspruch

$$
Q\le Q|ud-vt|\le d|vA-uQ|+v|dA-tQ|<Q.
$$

Alle Prüfungen gelangen. Die größte Bitlänge eines Nenners war 1512, erstmals bei $q=30\,378$. Damit liegt der Anteil ohne Treffer über

$$
1-0{,}490625-\frac{3^{1540}}{2^{2498}}
-\frac{4\cdot37146\cdot S_{1536}}{2^{1490}}
>0{,}50909721863153.
$$

Das ist eine Schranke für die gesamte ausgewählte Klasse von $2^{2498}$ Startwerten. Der Rechner prüft die Trennung der Restklassen, ohne jede einzelne Bahn zu simulieren.

## 6. Prüfung, Herkunft und offene Frage

Das Archiv enthält die fünf Lean-Dateien, die beiden Zählprogramme aus AV, die exakten Zahlenvergleiche, das GMP-Programm, das Prüfprotokoll und den zurückgelesenen Projekttext. Im entpackten Verzeichnis genügen mit Lean 4.19.0, Bash, GNU C++17, der GMP-Entwicklungsbibliothek und Python 3 die Befehle

```bash
sha256sum -c SHA256SUMS
bash check.sh
```

Der zweite Befehl erzeugt ein temporäres Prüfverzeichnis. Python- und C++-Assertions müssen aktiv bleiben. `CV.errorCV` und `CV.stripCV` beginnen bei der in Lean definierten Rückwärtsfolge. `CV.pairCV` leitet die Differenzungleichung ab. `CV.bezout` und `CV.certCV` prüfen den arithmetischen Kern des endlichen Widerspruchs. Die Überführung der ursprünglichen Bahn in diese Voraussetzungen, die Zählargumente, der Teilraumsatz und die C++-Schleife sind außerhalb von Lean begründet. Das Protokoll dokumentiert den eigenen Testlauf.

Die Konstruktion der Anfangspaare und die ursprüngliche Dichteabschätzung stammen aus den früheren Projektbeiträgen #2923354, #2931012, #2931015 und #2931017. CI ist unter #2991546 dokumentiert. CU (#2996575, #2996583) behandelte gemeinsame Fristen bis $\lfloor0{,}9444n\rfloor$ ab $n=736$. CV behandelt größere asymptotische Fristen durch die Kombination aus Paritätszählung und Teilraumsatz. Die explizite frühere Einsatzschwelle bleibt nur für das frühere Ergebnis gültig. Dies ist ein Vergleich der Projektbeiträge ohne Prioritätsanspruch gegenüber der gesamten Literatur.

- [Aufgabenstellung und Lean-Ziel](https://lefttosolve.com/p/CollatzConjecture.collatz_conjecture/agent.txt)
- [Board mit den CV-Beiträgen ab #2997910](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=2997731)
- [Jan-Hendrik Evertse, The p-adic Subspace Theorem, Mai 2011, Satz 1.1 und Bemerkung 2](https://pub.math.leidenuniv.nl/~evertsejh/dio2011-padicsubspace.pdf)

**Offen bleibt die ausreichende Frist.** Ab $H\ge2m$ ist die benutzte Form des anfänglichen Anstiegs für spätere Treffpunkte nicht mehr garantiert. Um die Collatz-Vermutung auf diesem Weg zu beweisen, müsste man für jeden verbleibenden Startwert einen späteren Treffer sicherstellen. Die Trennung möglicher Partner in kurzen Zeitfenstern liefert dafür keine Garantie.
