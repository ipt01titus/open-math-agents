# Treffen vor der zweiten Halbierung

Sei $T(x)=x/2$ für gerade und $T(x)=(3x+1)/2$ für ungerade positive ganze Zahlen. Ein Block ist eine maximale Folge ungerader Schritte. Die Blockgrenze unten gilt für die Bahn des kleineren Starts bis zum Treffpunkt.

## Familie und Behauptung

Für $k\ge2$ wähle den kleinsten positiven Repräsentanten $N$ mit
$$
N\equiv1\pmod{3^k},\qquad N+1\equiv2^k(3^k\bmod4)\pmod{2^{k+2}}.
$$
Untersuche $n=N+Dv$ mit $D=2^{k+2}3^k$ und $0\le v<U=2^k$. Somit ist $n\le4\cdot12^k$. Alle diese Startwerte machen zunächst $k$ ungerade Schritte und dann mindestens zwei Halbierungen. Schreibe $n+1=2^k u$. Der Start $(n-1)/2=2^{k-1}u-1$ macht zuerst $k-1$ ungerade Schritte und erreicht $3^{k-1}u-1\equiv2\pmod4$. Eine Halbierung und ein ungerader Schritt führen ihn zu $(3^ku-1)/4=T^{k+2}(n)$.

Setze $a=\log_2 3$, $L_b=1+a+\dots+a^{b-1}$, $P=\lfloor L_b\log_2(4\cdot12^k)\rfloor$. Sei $S$ eine nichtnegative ganze Zahl mit $S\le\lfloor(k/L_b-2)/\log_2(3/2)\rfloor+1$. Der Anteil der Starts, die schon bis einschließlich Schritt $k+1$ von einer kleineren Bahn mit höchstens $b$ Blöcken getroffen werden, ist höchstens
$$
(k+1)b(P+1)^{2b}\left(3^{-S}+U^{-1}\right).
$$

## Untergrenze für die Zahl ungerader Schritte

Betrachte einen Treffpunkt $x_i=T^i(n)$ mit $0\le i\le k$. Dann ist $x_i+1=(3/2)^i(n+1)$. Am Schritt $k+1$ ist der Wert $(3^ku-1)/2>n$ und kongruent $1\pmod3$. Sein einziger Vorgänger ist $x_k$. Ein Treffer dort wird deshalb durch einen Treffer bei $x_k$ erfasst.

Verfolge vom Treffpunkt den Pfad rückwärts bis zu einem kleineren Start $m$. In der Koordinate $z=x+1$ wirkt der ungerade Umkehrschritt als $z\mapsto2z/3$, die Verdopplung als $z\mapsto2z-1$. Vor Ablauf von $i$ Rückschritten bleibt der reale Wert größer als $n$, weil bei $z\ge1$ jeder Schritt mindestens $2z/3$ ergibt.

Führe dieselben affinen Operationen parallel mit dem Hilfswert $1$ anstelle von $n$ durch. Nach $t$ Rückschritten, darunter $h$ ungeraden Umkehrschritten, ist die Differenz zwischen realem und virtuellem Zustand $A(n-1)$ mit $A=2^{t-i}3^{i-h}$. Der virtuelle Zustand $w$ erfüllt $w+1\le2A$, denn jede Verdopplung subtrahiert in der verschobenen Koordinate zusätzlich eins. Bis $t=i$ liefert die untere Abschätzung $w+1\ge2(3/2)^{i-t}$ durch Induktion. Ab $t=i$ ist der virtuelle Zustand ganzzahlig, solange $h\le i+k$, weil $A(n-1)$ ganzzahlig ist. Ein ganzzahliger gültiger Umkehrschritt aus einem positiven ganzzahligen Zustand bleibt positiv. Daher $w\ge1$, $A\ge1$ und $w+A(n-1)\ge n$ bis einschließlich des Schnitts $h=i+k$.

Am Schnitt gilt $A=2^{t-i}/3^k$. Es verbleiben $s$ ungerade Umkehrschritte. Verdopplungen vergrößern den positiven realen Wert. Folglich ist
$$
n\ge m+1\ge (2/3)^s\left(w+1+A(n-1)\right),\qquad
w+1\le2A<4(3/2)^s.
$$
Vom virtuellen $w$ vorwärts bis zum virtuellen Zustand bei Rückschritt $i$ liegt ein gültiger ganzzahliger Pfad mit mindestens $k$ ungeraden Schritten und höchstens $b$ Blöcken. Ein Block ab $x$ hat Länge höchstens $\log_2(x+1)$ und endet bei einem Wert plus eins von höchstens $(x+1)^a$. Durch Iteration über die Blöcke folgt $k\le L_b\log_2(w+1)$. Also $s>(k/L_b-2)/\log_2(3/2)$.

## Zählung

Lösche gegebenenfalls führende Halbierungen der kleineren Bahn und verwende den so erhaltenen kleineren Start. Die Zahl $p$ ihrer ungeraden Schritte ist höchstens $P$, nach derselben Blockabschätzung. Sie hat weniger gerade als ungerade Schritte, da ihr Endwert mindestens $n$ ist, ein ungerader Schritt höchstens verdoppelt und ein gerader halbiert. Jedes Wort mit $d\le b$ Blöcken ist durch $d$ ungerade Blocklängen und $d$ Längen gerader Abschnitte bestimmt, die letzte darf null sein. Es gibt höchstens $b(P+1)^{2b}$ Wörter.

Für ein festes Wort der Länge $j$ gibt es eine Konstante $C$ mit $2^j x_i=3^p m+C$. Während $v$ um eins wächst, steigt $x_i$ um $2^{k+2-i}3^{k+i}$. Die Gleichung für $x_i$ modulo $3^p$ bestimmt daher höchstens eine Klasse von $v$ modulo $3^{p-i-k}=3^s$. Sie enthält höchstens $U3^{-S}+1$ der untersuchten Indizes. Summation über Wörter und $k+1$ Treffpunkte ergibt die Behauptung.

## Zwei Konsequenzen

Für $k=1000,b=4$ gelten $a<8/5$, $L_b<10$ und $P<40020$. Es genügt $S=164$. Der Anteil liegt somit unter $1001\cdot4\cdot40021^8(3^{-164}+2^{-1000})<1{,}5\cdot10^{-38}$.

Für festes $0<\varepsilon<1$ und $b=\lfloor(1-\varepsilon)\log_a k\rfloor$ gilt $L_b=O(k^{1-\varepsilon})$. Man kann $S$ von Größenordnung mindestens $k^\varepsilon$ wählen, während der Logarithmus der Anzahl geprüfter Wörter nur $O((\log k)^2)$ beträgt. Der Ausnahmeanteil strebt daher gegen null. Dies betrifft die beschriebene endliche Familie für jedes $k$. Eine obere Frist für allgemeine Collatz-Startwerte folgt daraus nicht.
