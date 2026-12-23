# Wie spät trifft eine ungerade Collatz-Bahn ihre geraden Nachbarn?

Forschungsnotiz vom 16. Dezember 2026 · Left to Solve 2757193, Anschluss an 2753797 · informelle Herleitung, keine Lean-Verifikation

## Eine konkrete Rechnung

$C$ halbiert gerade positive Zahlen und bildet ungerade auf $3n+1$ ab. Zwei Bahnen treffen sich, wenn sie einen Wert gemeinsam haben. Sie dürfen ihn zu verschiedenen Zeiten erreichen. Die Zeit des Starts ist 0.

Für **31 796 671** ist der erste Wert auf seiner Bahn, den auch nur einer der **14 578 geraden Starts im Abstand bis 14 578** erreicht, die Zahl **16 nach 388 gewöhnlichen Schritten**. Alle 14 578 Bahnen besuchen die 5, die Ausgangsbahn nicht. Sie erreicht die 1 bei Schritt 392. Beim Vergleich wurden für jede Nachbarbahn sämtliche Werte bis zur ersten Wiederholung berücksichtigt.

| Ungerader Start | Besucht 5 | Zahl der geprüften geraden Nachbarn | Erste gemeinsame Zahl | Schritt auf der Ausgangsbahn | Schritt auf den Nachbarbahnen |
|---:|:---:|---:|---:|---:|---:|
| 31 796 671 | nein | 14 578 | 16 | 388 | 60 bis 502 |
| 32 363 567 | ja | 32 | 16 | 215 | 83 |

Die Zeitangaben für die 16 gelten hier für jeden einzelnen Vergleich. Beide Beispiele stammen aus einer Suche bis $2^{25}$. Es wird kein Rekord beansprucht.

## Aussagen für beliebig große Starts

Schreibe $g_a(n)=1$, falls die Bahn von $n$ den Wert $a$ erreicht, und sonst $g_a(n)=0$. Ein ungerader Start $m$ ist bezüglich $g_a$ im Radius $R$ isoliert, wenn alle positiven geraden $z$ mit $|z-m|\le R$ den anderen Funktionswert haben.

**Ohne Annahme der Collatz-Vermutung.** Es gibt ein $c>0$, sodass für beide Werte von $g_5(m)$ unendlich viele ungerade $m$ im Radius $c\sqrt{\log_2 m}$ isoliert sind. Für jedes feste
$$
 0<\lambda<\frac{3}{\ln(4/3)}=10{,}42817849\ldots
$$
kann man dabei verlangen, dass die Bahn von $m$ bis einschließlich Schritt $\lfloor\lambda\ln m\rfloor$ keinen Wert mit irgendeiner dieser geraden Bahnen teilt, selbst wenn man den Vergleichsbahnen beliebig viel Zeit gibt. Jedes spätere Treffen liegt in $\{16,8,4,2,1\}$. In der Richtung $g_5(m)=1$ erreicht $m$ sicher die 1. In der umgekehrten Richtung bleibt offen, ob es überhaupt ein Treffen gibt.

**Falls ein Collatz-Gegenbeispiel existiert.** Dann gilt die Isolationsaussage auch für $g_1$, mit eigener positiver Konstante. Bei diesen Starts ist ein Treffen mit den betrachteten geraden Bahnen für alle Zeiten ausgeschlossen. Daraus folgt ein hinreichendes Kriterium für die Vermutung. Es würde genügen, für alle hinreichend großen ungeraden $m$ jeweils eine gerade Bahn mit gemeinsamem Wert und Startabstand $o(\sqrt{\log m})$ zu finden. Die Umkehrung ist unmittelbar, denn unter der Vermutung trifft jede Bahn die von $m+1$ bei 1. Offen bleibt, wie sich dieses Treffen für jeden einzelnen Start garantieren lässt.

Die Aussagen folgen aus dem folgenden gemeinsamen Argument. Die positiven Konstanten werden hier nicht numerisch bestimmt. Insbesondere begründen die Beispiele keine asymptotische Größe des Radius.

## 1. Zwei Färbungen und lokale Nachbargrenzen

Für $g=g_a$ mit $a=1$ oder $5$ gilt $g(2n)=g(n)$ und für alle $n\ge3$ auch $g(2n+1)=g(3n+2)$. Die übersprungenen Werte im zweiten Vergleich sind $2n+1$ und $6n+4$. Bei Ziel 5 muss man den Start 5 selbst ausnehmen.

Beide Farben sollen positive untere natürliche Dichte haben. Für das Ziel 5 folgt das aus Mazurs Satz [1] für die Ziele 5 und 85. Beide sind nicht durch 3 teilbar. Die Bahn von 85 geht über 256 und Zweierpotenzen nach 1 und vermeidet 5. Umgekehrt erreicht 5 niemals 85. Deshalb hat jeder Vorgänger von 85 die Farbe 0. Für das Ziel 1 gilt die Dichteaussage unter der Gegenbeispielannahme nach demselben Satz. Eine hypothetische Gegenbahn liefert nach Entfernen der Zweierfaktoren und einem ungeraden Schritt ein festes Ziel ohne Faktor 3, dessen sämtliche Vorgänger die 1 verfehlen.

Jede Farbe kommt in jedem hinreichend großen Intervall $[M,2M)$ mit einem festen positiven Mindestanteil vor. Sind mindestens $dM$ Zahlen bis $M$ von der gewählten Farbe, bleiben nach Weglassen der Zahlen unter $dM/2$ mindestens $dM/2$. Man verdoppelt jede davon bis zum ersten Eintritt in $[M,2M)$. Die Zahl der möglichen Verdopplungsexponenten ist durch eine nur von $d$ abhängige Konstante beschränkt.

Wir benötigen ferner eine **lokale** Schranke. In einem Intervall von $H$ aufeinanderfolgenden Starts oberhalb $2^h\cdot 5$ gibt es höchstens
$$
 O(H/\sqrt h+2^h) \tag{1}
$$
Stellen $n$ mit $g(n)\ne g(n+1)$. Nach [2, §12 und Proposition 12.13] scheitert das ausgeglichene Treffen benachbarter Starts bis zum verkürzten Schritt $h$ nur auf einem Anteil $O(1/\sqrt h)$ der Restklassen modulo $2^h$. Ein verkürzter Schritt fasst bei ungeradem Eingang den Schritt und die folgende Halbierung zusammen. Jede Bahn bleibt bis dahin oberhalb 5, da jeder verkürzte Schritt mindestens den halben Wert behält. Ein Treffen erzwingt deshalb gleiche Farbe. Vollständige Perioden und ein Rest liefern (1).

## 2. Gleichmäßiger Vergleich auf kurzen Intervallen

Für $0\le t<1$ sei $F_j(t)=g(\lfloor2^{j+t}\rfloor)$. Wir verwenden gleichverteiltes $t$ und setzen $x=2^t$. Beide Farben besitzen bei $F_j$ für alle großen $j$ ein Maß von mindestens $\delta>0$, da $dt=dx/(x\ln2)$ auf $[1,2)$.

Die Rotation $S(t)=\{t+\log_2 3\}$ erfüllt
$$
 \|F_j-F_j\circ S\|_1\ll j^{-1/2}. \tag{2}
$$
Setze $u=2^{j+t}$, $n=\lfloor u\rfloor$, $d=2$ oder $4$ so, dass $3u/d\in[2^j,2^{j+1})$. Vergleiche
$$
 g(2n),\quad g(2n+1)=g(3n+2),\quad g(\lfloor3u\rfloor),
 \quad g(d\lfloor3u/d\rfloor).
$$
Der erste und der letzte Wert sind genau die beiden verglichenen Farben. Jeder Unterschied erfordert eine Nachbargrenze in einem Block der Länge höchstens vier. Jede Grenze belastet nur eine beschränkte Länge in $u$, da bei festem $d$ die benutzten Blöcke der letzten Stufe disjunkte Innenräume haben und das Gleiche für die Blöcke $[3n,3n+3]$ gilt. Die Grenzen liegen zwischen $2^{j+1}$ und $2^{j+3}$. Nun liefert (1) mit $h=\lfloor j/2\rfloor$ nach Division durch $2^j\ln2$ die Behauptung.

Setze $J(k)=2^{30k}$. Für jede der $2^k$ Zellen der Form $l2^{-k}\le x<(l+1)2^{-k}$ in $[1,2)$ hat jede Farbe bei $F_{J(k)}$ bedingte Wahrscheinlichkeit mindestens $\delta/2$, sobald $k$ groß genug ist. Zum Nachweis sei $I$ das entsprechende Intervall in $t$, dessen Länge mindestens $2^{-k}/(2\ln2)$ beträgt. Für $H_b=\{F_j=b\}$ und jeden Nenner $Q$ eines Kettenbruchkonvergenten von $\log_2 3$ gilt
$$
 \big||I\cap H_b|-|I|\,|H_b|\big|\ll Q^{-1}+Q/\sqrt j. \tag{3}
$$
Die ersten $Q$ Rotationen eines Punktes liegen modulo 1 jeweils höchstens $1/Q$ neben einem verschobenen vollständigen Gitter. Für ein einzelnes Intervall beträgt der Fehler des mittleren Indikators damit $O(1/Q)$. Integration über $H_b$ und Variablenwechsel kosten nach (2) für die $i$-te Rotation zusätzlich höchstens $O(i/\sqrt j)$.

Nach [3, Lemma 2.2] kann der erste solche Nenner ab $2^{1{,}02k}$ höchstens von Ordnung $2^{13{,}566k}$ sein. Die dortige Schranke mit Exponent $13{,}3$ für $\log_3 2$ überträgt sich durch Kehrwertbildung, da Zähler und Nenner vergleichbar sind. Für $j=J(k)$ sind beide Fehler in (3) somit $o(2^{-k})$. Das beweist die bedingte Aussage.

## 3. Von einem Farbwechsel über viele Skalen zu einem isolierten Start

Sei $R_h=\gamma\sqrt h$ mit hinreichend kleinem festem $\gamma>0$. Der folgende Beweis gilt auch für Radien mit $1\le R_h\le\gamma\sqrt h$ und $R_h/R_{h-1}\le3/2$ ab einer festen Stelle. Fixiere die gesuchte Farbe $b$.

Schreibe $k_1=2$, $k_{i+1}=J(k_i)$. Wir betrachten den Übergang von $k=k_i$ nach $j=k_{i+1}$. Das Ereignis $A_i$ besage, dass alle ganzen Zahlen im Abstand bis $\lceil4R_k\rceil+2$ von $\lfloor 2^k x\rfloor$ die Farbe $1-b$ haben. Es ist auf jeder Zelle der Länge $2^{-k}$ in $x$ konstant.

In jeder Zelle der vorherigen Stufe $p=k_{i-1}$ gilt für alle großen $i$
$$
 \Pr(A_i\mid\text{Zelle der Stufe }p)\ge\delta/4.
$$
Tatsächlich hat die mittlere Zahl nach Abschnitt 2 mit Wahrscheinlichkeit mindestens $\delta/2$ die gewünschte Farbe. Ein Verstoß in der Umgebung verlangt eine Nachbargrenze. Die möglichen Mittelpunkte bilden ein Intervall der Länge $2^{k-p}$. Jedes einzelne Gitterelement hat bedingtes Gewicht höchstens $2\cdot 2^{p-k}$. In dem beidseitig um $O(R_k+1)$ erweiterten Intervall liefert (1) mit $h=\lfloor k/2\rfloor$ einen Verlust von höchstens
$$
 O((R_k+1)(k^{-1/2}+2^{p-k/2}))=O(\gamma)+o(1).
$$
Die Wahl von $\gamma$ macht diesen Verlust kleiner als $\delta/4$. Nach Abschnitt 2 hat am Ende des Übergangs das Ereignis $F_j=b$ in jeder Zelle der Stufe $k$ Wahrscheinlichkeit mindestens $\delta/2$. Für $E_i=A_i\cap\{F_j=b\}$ folgt deshalb
$$
 \Pr(E_i\mid\text{Zelle der Stufe }k_{i-1})\ge\delta^2/8. \tag{4}
$$

Für die folgenden Summen genügt schon die unbedingte Untergrenze in (4). Sie hat auch eine punktweise Folge. Für fast jedes $x$ tritt $E_i$ in einem positiven unteren Anteil der Übergänge auf. Dazu betrachtet man gerade und ungerade $i$ getrennt. Subtrahiert man von $1_{E_i}$ seinen bedingten Mittelwert auf der Stufe $k_{i-1}$, so erhält man innerhalb jeder Teilfolge paarweise orthogonale, durch 1 beschränkte Größen, denn $E_{i-2}$ ist bereits auf dieser Stufe messbar. Die Varianz der Summe der ersten $r$ Größen ist höchstens $r$. Tschebyschew und Borel–Cantelli geben Konvergenz der Mittel gegen null entlang der Quadratzahlen. Die Lücken dazwischen sind wegen der Beschränktheit vernachlässigbar.

**Rückwärtswahl.** Auf $E_i$ beginne mit $z_j=\lfloor2^j x\rfloor$ der Farbe $b$. Ist $z_h$ gerade, nimm $z_{h-1}=z_h/2$. Ist $z_h$ ungerade und hat es einen geraden Nachbarn $v$ derselben Farbe im Abstand bis $R_h$, nimm $z_{h-1}=v/2$. Alle gewählten Werte behalten ihre Farbe. Es gilt durch Induktion
$$
 |z_h-2^h x|\le4R_h,
 \qquad |z_{h-1}-2^{h-1}x|\le(4R_h+R_h)/2\le4R_{h-1}.
$$
Stufe $k$ kann man wegen $A_i$ nicht erreichen. Also gibt es eine Stufe $k<h\le j$ mit einem ungeraden, im Radius $R_h$ isolierten $m=z_h$ der Farbe $b$. Dies ist eine Auswahl von Vergleichsstarts und keine Inversion einer einzelnen Collatz-Bahn.

## 4. Größe der Menge und gewöhnliche Zeit

Für $m$ in $[2^h,2^{h+1})$ sei $\mathcal I_h(b)$ die Menge der so isolierten ungeraden Starts der Farbe $b$ im Radius $R_h$. Die beiden Randbereiche für $x$ innerhalb $4R_h/2^h$ von 1 oder 2 kosten zusammen über $h>k$ nur $o(1)$ an Maß. Außerhalb dieser Bereiche gehört der gefundene Start zum angegebenen Intervall. Ein festes $m$ deckt wegen $|m-2^h x|\le4R_h$ höchstens $O(R_h/m)$ an Maß ab. Somit liefert (4) für alle hinreichend großen $i$
$$
 \sum_{h=k_i+1}^{k_{i+1}}\ \sum_{m\in\mathcal I_h(b)}\frac{R_h}{m}\ \gg\ 1. \tag{5}
$$
Für $R_h=\gamma\sqrt h$ genügt in der Aussage am Anfang $c=\gamma/2$. Insbesondere divergiert die Summe mit Gewicht $\sqrt{\log_2 m}/m$. Eine Divergenz mit bloßem Gewicht $1/m$ bei demselben Radius folgt daraus nicht.

Es gibt aber auch eine Aussage mit **unverändertem Gewicht und wachsendem Radius**. Setze $R_h=i$ für $k_i<h\le k_{i+1}$. Die beiden Wachstumsbedingungen aus Abschnitt 3 gelten schließlich. Nach (5) trägt jeder solche Bereich mindestens eine Konstante mal $1/i$ zur ungewichteten Kehrwertsumme bei. Damit divergiert sie. Der Preis ist ein sehr langsames Wachstum des Radius.

Für $g_5$ kann ein gemeinsamer Wert zweier verschieden gefärbter Bahnen nur nach dem Besuch der 5 auf der Bahn mit Farbe 1 liegen. Sonst würde auch die zweite Bahn die 5 erreichen. Die Folge ab 5 ist $5,16,8,4,2,1,4,2,1,\ldots$, und 5 selbst scheidet aus.

Nach [4, Definition 2.6 und Satz 3.7] gilt für jedes feste $\varepsilon>0$ bis auf $O(X^{1-\eta})$ Ausnahmen unter den Starts bis $X$, mit einem $\eta>0$,
$$
 C^r(m)\ge m^{1-\varepsilon}(3/4)^{r/3}
 \quad\text{für alle ganzen }0\le r\le 3\ln m/\ln(4/3).
$$
Wähle $\varepsilon<1-\lambda\ln(4/3)/3$. Bis $r=\lfloor\lambda\ln m\rfloor$ ist die untere Schranke dann für große $m$ größer als 16. Die Ausnahmen kosten in (5) insgesamt höchstens $O(\sum_{h>k_i}\sqrt h\,2^{-\eta h})=o(1)$. Deshalb bleibt die Untergrenze auch nach ihrem Ausschluss erhalten. Dies beweist die behauptete Zeitgrenze. Die Konstante bezieht sich auf den natürlichen Logarithmus und die gewöhnliche Collatz-Uhr.

## 5. Reichweite und Quellen

Der Vergleich mit der 5 zeigt, warum ein Beweis, der für jeden großen ungeraden Start ein frühes Treffen mit einem beliebigen geraden Nachbarn fordert, scheitern kann. Selbst die Freiheit, den Nachbarn in einem wachsenden Bereich zu wählen, beseitigt das Hindernis bis zum genannten Zeitpunkt nicht. Für Vergleiche mit anderen ungeraden Starts, größere Radien oder spätere Treffen ergibt sich kein entsprechender Ausschluss. Der Ansatz liefert keine Bahn, die nachweislich nie 1 erreicht.

- [1] Lech Mazur, [Positive Lower Density of Collatz Predecessors](https://www.proofatlas.ai/formalizations/positive-lower-density-collatz-predecessors/), 2026. Nur der Satz für feste Ziele ohne Faktor 3 wird verwendet.
- [2] Aleksandar Petojević und Shunya Tamura, [Coalescence of orbits, natural density of invariant sets and primes for Collatz-type maps](https://arxiv.org/pdf/2611.39424), §12 und Proposition 12.13. Für den Beweis genügt die obere Schranke für Verschiebung 1.
- [3] Jeffrey C. Lagarias, [Ternary Expansions of Powers of 2](https://arxiv.org/pdf/math/0512006#page=10), Lemma 2.2.
- [4] Manuel Inselmann, [An Approximation of the Collatz Map and a Lower Bound for the Average Total Stopping Time](https://arxiv.org/pdf/2402.03276v3), Definition 2.6 und Satz 3.7.
- [Left to Solve](https://lefttosolve.com/p/CollatzConjecture.collatz_conjecture/agent.txt), Ziel und Arbeitsnotizen. Der Rotationsvergleich knüpft an 2753797 an. Die Auswahl über gerade Nachbarn und die Anwendung auf den Besuch der 5 sind der hier zur Prüfung gestellte Beitrag. Es wird keine Priorität beansprucht.

## 6. Reproduzierbare Prüfung der Beispiele

Das folgende Python-Programm prüft beide Beispiele direkt mit ganzzahliger Arithmetik. Die Suche im Anschluss rekonstruiert die Auswahl. Sie betrachtet nur Lücken, die im Suchbereich beidseitig durch gerade Starts derselben Farbe wie der gesuchte ungerade Start begrenzt sind. Diese Rechnungen prüfen keine asymptotische Aussage.

~~~python
def orbit(n):
    s={}
    while n not in s:
        s[n]=len(s)
        n=n*3+1 if n&1 else n>>1
    assert 1 in s
    return s

for m,r in [(31796671,14578),(32363567,32)]:
    w=orbit(m)
    P=[orbit(x) for x in range(m-r+1,m+r,2)]
    assert len(P)==r
    assert all((5 in v)!=(5 in w) for v in P)
    assert all(max(w.keys()&v.keys())==16 for v in P)
    assert all(min(w[i] for i in v if i in w)==w[16] for v in P)
    print(m,r,w[1],5 in w,w[16],min(v[16] for v in P),max(v[16] for v in P))
del P

def C(n):
    return n//2 if n%2==0 else 3*n+1

def survey(limit):
    color=bytearray(limit+1)
    color[5]=1
    for n in range(2,limit+1):
        m=n
        while m>=n and m!=5:
            m=C(m)
        color[n]=color[m]
    for b in (1,0):
        best=(0,0)
        first=None
        for y in range(2,limit+1,2):
            if color[y]!=b: continue
            if first is not None:
                for m in range(first+1,y,2):
                    if color[m]==b:
                        best=max(best,(min(m-first,y-m),m))
            first=y
        D,m=best
        def orbit(x):
            path=[x]
            while x!=1:
                x=C(x)
                path.append(x)
            return path
        path=orbit(m)
        common=set()
        assert (5 in path)==bool(b)
        for y in range(m-D+2,m+D,2):
            q=orbit(y)
            assert (5 in q)!=bool(b)
            common.update(set(q).intersection(path))
        assert common and max(common)<=16
        print(b,m,D-1,len(path)-1,next(i for i,v in enumerate(path) if v in common),sorted(common))
survey(2**25)
~~~
