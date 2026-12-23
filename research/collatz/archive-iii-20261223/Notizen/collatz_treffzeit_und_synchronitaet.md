# Wie viele Starts teilen sich eine Treffzeit?

Forschungsnotiz vom 15. Dezember 2026. Die Beweise unten sind auf Papier geführt. Die Literaturannahmen sind getrennt ausgewiesen. Es wird keine Priorität für die Folgerungen beansprucht.

Die gewöhnliche Collatz-Abbildung $C$ halbiert gerade Zahlen und schickt ungerade Zahlen auf $3x+1$. Die Abbildung $T$ schließt bei ungeradem Eingang die nächste Halbierung ein. Alle Starts sind positiv. Gesucht ist ein Besuch der 1 für jeden Start, wobei für 1 die Zeit null genügt. Beide Abbildungen stellen hierfür dieselbe Frage, da der übersprungene Zwischenwert stets größer als 1 ist.

## Ergebnisse

Für $F=C$ oder $T$ und eine nichtleere endliche Zielmenge $B$ sei $\tau_F(x)$ der erste Zeitpunkt $i\ge0$ mit $F^i(x)\in B$. Bleibt der Besuch aus, setzen wir $\tau_F(x)=\infty$. Für ganzzahliges $X\ge1$ und $1\le b=|B|\le X$ gilt unter der Nachbarschätzung [1]

$$
\sup_{t\ge0,\ t\text{ endlich}}
\#\{1\le x\le X:\tau_F(x)=t\}
\ll \frac{X}{\sqrt{1+\log(X/b)}}. \tag{1}
$$

Die Konstante ist unabhängig von der Lage der Ziele und von der Zeit. Die Zielmenge darf sich mit $X$ ändern. Für ein festes Ziel $a$ mit $3\nmid a$ hat das Maximum unter den zusätzlichen Literaturresultaten [2,3] genau die Größenordnung $X/\sqrt{\log X}$. Dies betrifft den häufigsten Zeitpunkt, nicht jeden einzelnen Zeitpunkt.

Zwei Starts heißen synchron, wenn sie bei derselben Anzahl von $T$-Schritten denselben Wert annehmen. Für jeden festen Start $a$ gilt unter [1,2] die Alternative

- Ist seine Bahn schließlich periodisch, so hat seine synchrone Klasse positive untere natürliche Dichte.
- Ist seine Bahn nicht schließlich periodisch, so enthält jede einzelne Klasse mit festgelegtem Zeitversatz zu $a$ höchstens $O(X/\sqrt{1+\log X})$ Starts bis $X$, gleichmäßig in $a$ und im Versatz.

Im zweiten Fall können dennoch positiv viele Starts die Bahn mit unterschiedlichen Versätzen treffen. Die Untergrenze aus [2] und die Obergrenze für eine einzelne Klasse betreffen verschiedene Mengen.

## 1. Endliche Zählung mit beschränkter Größenskala

Wir färben $x$ mit $f(x)=\tau_F(x)$. Nur endliche Farben werden gezählt. Für reelles $Y$ sei $A_t(Y)$ die Anzahl der $1\le x\le Y$ mit Farbe $t$. Sei $R_t$ die Zahl der Anfänge maximaler Intervalle dieser Farbe in $[1,3X]$ und $R=\sum_t R_t$. Für $u=1$ zählt ein Intervallanfang ebenfalls.

Bei geradem Vorgänger $u=2n$ ist die neue Farbe $t+1$, wenn $f(n)=t$ und $u\notin B$. Beim ungeraden Vorgänger $u=(2n-1)/3$, möglich für $n\equiv2\pmod3$, ist die neue Farbe $t+s$ mit $s=1$ für $T$ und $s=2$ für $C$. Auszunehmen sind $u\in B$ und bei $C$ zusätzlich $2n\in B$. Die Menge $E$ aller $n$ mit mindestens einer dieser Ausnahmen hat Größe höchstens $2b$, da jede der beiden Vorgängerformeln injektiv ist. Schreibe $e_t=\#\{n\in E:f(n)=t\}$.

Beginne mit $Y_0=X$ und einer beliebigen endlichen Farbe $t_0$. Wähle bei jedem Schritt anhand der aktuellen Größe $Y$ eine der folgenden Fortsetzungen.

1. Bei $Y<3X/2$ setze $Y'=2Y$, $t'=t+1$. Jeder gerade Vorgänger $u$ der gewünschten Farbe bringt auch seinen Nachbarn $u-1$ ein, außer wenn $u$ ein Intervallanfang ist. Die Paare sind disjunkt. Somit gilt
   $$A_{t'}(Y')\ge 2A_t(Y)-2e_t-R_{t'}.$$
2. Bei $Y\ge3X/2$ setze $Y'=2Y/3$, $t'=t+s$. In jedem Intervall aus $r$ aufeinanderfolgenden Zahlen liegen mindestens $(r-2)/3$ Zahlen mit Rest 2 modulo 3. Daher gibt es mindestens $(A_t(Y)-2R_t)/3-e_t$ geeignete ungerade Vorgänger, alle höchstens $Y'$. Wieder paaren wir $u$ mit $u-1$. Auch $u=1$ wird über den Intervallanfang abgerechnet. Es folgt
   $$A_{t'}(Y')\ge \tfrac23 A_t(Y)-\tfrac43 R_t-2e_t-R_{t'}.$$

Stets gilt $X\le Y'<3X$. Division durch $Y'$ lässt die Hauptterme genau zu $A_t(Y)/Y$ werden. Weil die Farben strikt steigen, erscheint jeder Intervallanfang höchstens einmal in der Rolle der Eingangsfarbe und höchstens einmal in der Rolle der Ausgangsfarbe. Für jede endliche Teilstrecke ist die gesamte Abnahme der normierten Zählung daher höchstens $((7/3)R+4b)/X$. In $[1,3X]$ kommen nur endlich viele endliche Farben vor, also endet die Rechnung spätestens bei einer unbelegten Farbe. Damit gilt rein kombinatorisch

$$
\boxed{A_{t_0}(X)\le \tfrac73 R+4b.} \tag{2}
$$

Entscheidend ist, dass die Fehler über alle Farben zusammen gezählt werden. Eine separate globale Fehlerabschätzung in jedem Schritt würde mit der Zahl der Schritte wachsen.

## 2. Wie viele Intervallanfänge gibt es?

Ein benachbartes Paar heißt bis $h$ ausgeglichen, wenn nach $h$ verkürzten Schritten die Werte und die Anzahlen ungerader Eingänge übereinstimmen. Das Ereignis hängt nur vom Startrest modulo $2^h$ ab. Bei Verschiebung beider Starts um $2^h$ bleiben die Paritäten fest und bei gleichem Zähler $p$ steigen beide Endwerte um $3^p$. Bezeichne den Anteil nicht ausgeglichener Reste mit $q_h$.

Bis $3X$ gibt es höchstens $3Xq_h+2^h$ nicht ausgeglichene Nachbarpaare. Jedes ausgeglichene Paar trifft sich gleichzeitig unter $T$ und nach $h+p\le2h$ gewöhnlichen Schritten auch gleichzeitig unter $C$. Wenn keiner der beiden Starts sein Ziel bis dahin besucht hat, haben sie dieselbe erste Treffzeit, möglicherweise beide unendlich.

Jeder Zielwert besitzt unter $F$ höchstens zwei direkte Vorgänger. Daher erreichen höchstens $b(2^{2h+1}-1)$ Starts die Zielmenge bis Zeit $2h$. Jeder solche Start liegt in höchstens zwei Nachbarpaaren. Damit

$$
 R\le1+3Xq_h+2^h+2b(2^{2h+1}-1). \tag{3}
$$

Nach [1] gilt $q_h\ll (1+h)^{-1/2}$, mit trivialer Ergänzung bei $h=0$. Die Voraussetzung für die Standardparameter ist $3<2^2$. Setze $h=\lfloor\tfrac14\log_2(X/b)\rfloor$. Dann gilt $b2^{2h}\le\sqrt{bX}$. Einsetzen in (2) und (3) beweist (1). Insbesondere benötigt die Obergrenze keine Konvergenzannahme.

## 3. Der Zeitversatz einer nichtperiodischen Bahn

Seien alle $T^j(a)$ verschieden. Setze $f(x)=i-j$ bei $T^i(x)=T^j(a)$ und $f(x)=\infty$, falls es kein solches Paar gibt. Die Differenz ist eindeutig, denn zwei verschiedene Differenzen würden nach gemeinsamer Fortsetzung zwei verschiedene Indizes auf der Bahn von $a$ mit gleichem Wert liefern. Die Farbe 0 ist genau die synchrone Klasse von $a$.

Für jeden Vorgänger unter $T$ erhöht sich jede endliche Farbe um eins. Bei gleicher Farbe zweier Starts setzt man deren Treffen mit der Bezugsbahn bis zum größeren der beiden Bezugsindizes fort. Damit sind die beiden Starts synchron. Die Umkehrung folgt aus der Eindeutigkeit der Farbe. Auch negative Farben sind zulässig. In (2) entfällt der Ausnahmeterm, in (3) entfällt der Term für frühe Besuche, da ein synchrones Treffen bereits gleiche Farben erzwingt. Mit $h=\lfloor\tfrac12\log_2 X\rfloor$ folgt die behauptete Obergrenze.

Umgekehrt liege $a$ im Einzugsgebiet eines Zyklus der Länge $L$ unter $T$. Wähle einen Zykluswert $z=T^j(a)$. Er ist teilerfremd zu 3, denn ein Zyklus enthält einen ungeraden Schritt, nach dem die Teilbarkeit durch 3 ausgeschlossen bleibt. Nach [2] erreichen positiv viele Starts $x$ den Wert $2z$ unter $C$ und damit $z$ unter $T$, auch wenn $2z$ selbst übersprungen wird. Sei $i$ eine solche verkürzte Zeit. Wähle $0\le r<L$ mit $i+r\equiv j\pmod L$. Dann ist $2^r x$ synchron zu $a$, wie ein gemeinsamer späterer Besuch von $z$ zeigt. Die Abbildung hat höchstens $L$ Urbilder und vergrößert den Start höchstens um $2^{L-1}$. Das beweist positive untere Dichte.

## 4. Schärfe für feste Ziele

Sei $B=\{a\}$, $3\nmid a$. Nach [2] erreicht für alle hinreichend großen $X$ mindestens ein Anteil $\eta_a>0$ der Starts bis $X$ den Wert $2a$ unter $C$, also $a$ unter beiden Regeln. Wähle in [3, Satz 1] zuerst einen festen Fehlerparameter $u$ mit $Ce^{-u}<\eta_a/2$ und danach eine feste Schranke $D\ge\max(2,a)$ mit $u\le c\log D$. Für $H=\log(X/D)$ und $\delta=\log2-\tfrac12\log3$ liegt dann bis auf diesen Fehler die erste verkürzte Zeit bis höchstens $D$ bei $H/\delta+O_a(\sqrt{\log X})$ und die dazugehörige Anzahl ungerader Schritte bei $H/(2\delta)+O_a(\sqrt{\log X})$.

Der erste Eintritt unter oder auf $D$ geschieht für beide Regeln am selben Wert, weil ein übersprungener Schritt den Eingang vergrößert. Die gewöhnliche Eintrittszeit ist die Summe der beiden Zähler. Unter den endlich vielen möglichen Eintrittswerten betrachten wir für jede Regel nur jene, die $a$ erreichen. Ihre Restzeiten bis $a$ sind beschränkt. Für mindestens $\eta_a X/2$ Starts liegen die jeweiligen ersten Treffzeiten daher in einem Intervall mit $O_a(\sqrt{\log X})$ ganzen Zahlen. Das Schubfachprinzip ergibt die passende untere Schranke für das Maximum.

Daraus folgt auch die Schärfe für den häufigsten Versatz an einer hypothetischen nichtperiodischen Bahn. Wähle auf dieser Bahn eine zu 3 teilerfremde Zahl $a$. Jeder Start, der $a$ nach $t$ verkürzten Schritten erreicht, hat bezüglich $a$ den Versatz $t$, also ist die Treffzeitklasse in der entsprechenden Versatzklasse enthalten. Für die Untergrenze reicht diese Inklusion. Ein Wechsel des Bezugspunktes auf der Bahn verschiebt alle Versätze um eine Konstante.

## 5. Reichweite und offene Stelle

Ein einzelnes Gegenbeispiel könnte in einen weiteren Zyklus geraten. Dann hätte seine synchrone Klasse positive untere Dichte. Bei nichtperiodischer Bahn müsste sich die positive Masse der Besucher dagegen auf mindestens eine Konstante mal $\sqrt{\log X}$ verschiedene Versätze verteilen. Hierfür wählt man als Bezugspunkt einen Bahnpunkt nach dem ersten ungeraden Schritt und wendet [2] auf dessen Doppeltes an. Die Verteilung auf viele Versätze ist möglich. Weder die obere Schranke pro Versatz noch die positive Gesamtmasse liefert eine kleinere Vergleichsbahn für jeden einzelnen Start.

## Literatur und Prüfumfang

1. A. Petojević und S. Tamura, [Coalescence of orbits, natural density of invariant sets and primes for Collatz-type maps](https://arxiv.org/abs/2611.39424), Sätze 13.19 und 13.49, insbesondere die Zusammenfassung auf S. 4. Verwendet wird nur die obere Schranke für den Standardfall und Abstand eins. Die Autoren verweisen für diesen Fall auf frühere Arbeit von David Leen.
2. L. Mazur, [Positive Lower Density of Collatz Predecessors](https://www.proofatlas.ai/formalizations/positive-lower-density-collatz-predecessors/), 2026. Der dort dokumentierte Lean-Satz betrifft jedes feste positive Ziel ohne Faktor 3 und gewöhnliche Schritte. Die Konstanten dürfen vom Ziel abhängen.
3. A. Younso, [Individual first landings and joint passage times for the Collatz map](https://hexagonmath.org/pdf/2612.01860v1), 14. Dezember 2026, Satz 1. Nur für die Schärfe in Abschnitt 4 verwendet.

Die angeführten Abschätzungen werden als externe Eingaben übernommen. Die neuen Schlussfolgerungen wurden nicht in Lean formalisiert. Die folgende Kontrolle prüft die endlichen Ungleichungen für konkrete Ziele und beide Schrittregeln. Der Test ersetzt keinen der allgemeinen Beweise.

```python
from collections import Counter
from itertools import product

def T(x):
    return (3*x+1)//2 if x%2 else x//2

def C(x):
    return 3*x+1 if x%2 else x//2

def balanced_residue_failures(h):
    def data(x):
        p = 0
        for _ in range(h):
            p += x%2
            x = T(x)
        return x,p
    return sum(data(x)!=data(x+1) for x in range(1,2**h+1))

def check(X,B,F):
    # Die Testbahnen erreichen 1. Ein verfehltes Ziel im Zyklus
    # wird nach dem Durchlaufen des Zyklus als unerreichbar markiert.
    labels = {}
    for x in range(1,3*X+1):
        v=x
        path=[]
        seen=set()
        while v not in labels and v not in B and v not in seen:
            seen.add(v)
            path.append(v)
            v=F(v)
        val = 0 if v in B else labels.get(v,None)
        if v in B:
            labels[v]=0
        for w in reversed(path):
            if val is not None:
                val+=1
            labels[w]=val
    starts=Counter()
    for x in range(1,3*X+1):
        if labels[x] is not None and labels[x]!=labels.get(x-1):
            starts[labels[x]]+=1
    R=sum(starts.values())
    counts=Counter(labels[x] for x in range(1,X+1) if labels[x] is not None)
    assert 3*max(counts.values(),default=0)<=7*R+12*len(B)
    for h in range(9):
        m=2**h
        assert m*R<=m*(1+m+2*len(B)*(2*m*m-1))+3*X*fail[h]
    # Prüfe beide lokalen Ungleichungen unabhängig von der Wahl des Maßstabs.
    E={u//2 for u in B if u%2==0} | {T(u) for u in B if u%2}
    errors=Counter(labels.get(n) for n in E)
    assert len(E)<=2*len(B)
    for P,Q,odd in [(X,1,False),(3*X-1,2,False),(3*X,2,True),(5*X,2,True)]:
        Y=P//Q
        Z=(2*P)//(Q*(3 if odd else 1))
        source=Counter(labels[x] for x in range(1,Y+1))
        dest=Counter(labels[x] for x in range(1,Z+1))
        for t,k in source.items():
            if t is None:
                continue
            j=t+1+int(odd and F==C)
            gain=dest[j]+2*errors[t]+starts[j]
            if odd:
                assert 3*gain>=2*k-4*starts[t]
            else:
                assert gain>=2*k

fail=[balanced_residue_failures(h) for h in range(9)]
sets=[{1},{2},{3},{7},{27},{16,23,27},{1,2,4,8},{13,26,52,104},{33,101,402}]
cases=list(product([16,63,256,1025,4096],sets,[C,T]))
for args in cases:
    check(*args)
print(len(cases), "Fälle bestanden")
```
