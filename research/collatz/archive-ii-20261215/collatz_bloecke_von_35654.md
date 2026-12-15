# Blöcke von 35 654 aufeinanderfolgenden Zahlen in jeder synchronen Collatz-Klasse

Sei $T(x)=x/2$ für gerade positive Zahlen und $T(x)=(3x+1)/2$ für ungerade. Mit $p_k(x)$ bezeichnen wir die Zahl der ungeraden Eingänge in den ersten $k$ verkürzten Schritten.

**Folgerung.** Wenn auch nur ein positives $n$ die 1 nie erreicht, gibt es beliebig weit oben Intervalle aus 35 654 aufeinanderfolgenden Zahlen, von denen keine die 1 erreicht. Alle Bahnen eines solchen Intervalls treffen sogar zu einer gemeinsamen verkürzten Zeit auf die Bahn desselben $n$. Bei der Konstruktion kann man zusätzlich verlangen, dass die Odd-Zähler aller Bahnen zu dieser Zeit mit dem von $n$ modulo einem vorgegebenen $d\ge1$ übereinstimmen.

## Die endliche Vorlage

Guo-Gang Gao untersuchte einen Block von 35 654 aufeinanderfolgenden Zahlen gleicher Höhe und Stoppzeit. Lagarias gibt den Anfang $2^{500}+1$ an. Für die verwendete verkürzte Abbildung liefert die unten reproduzierte Prüfung bei **jedem** $a=2^{500}+i$ mit $1\le i\le35654$ das erste Erreichen der 1 nach $h=2204$ Schritten mit $p=1075$ ungeraden Eingängen.

Quellen: [Gao, Discrete Mathematics 112 (1993), 261–267](https://doi.org/10.1016/0012-365X(93)90240-T), [Lagarias, kommentierte Bibliographie, Eintrag zu Gao](https://websites.umich.edu/lagarias/doc/3x%2B1bib.pdf).

## Kurzer Beweis für Intervalle möglicher Gegenbeispiele

Nach dem ersten ungeraden Schritt einer positiven Bahn ist der Zustand $y$ eine Einheit modulo 3. Das bleibt bei allen weiteren Schritten so. Wenn der Start die 1 nie erreicht, hat $y$ dieselbe Eigenschaft. Weil 2 die Einheitengruppe modulo $3^{1075}$ erzeugt, gibt es beliebig große $r$ mit $2^r y\equiv1\pmod{3^{1075}}$. Setze $t=(2^r y-1)/3^{1075}$. Verschiebe jeden Start der Vorlage um dieselbe Zahl $2^{2204}t$. Die ersten 2204 Paritäten bleiben erhalten; der Endwert wächst um $3^{1075}t$. Alle neuen Bahnen erreichen daher $2^r y$ und nach weiteren $r$ Halbierungen $y$. Durch diese Verschiebung entstehen beliebig weit entfernte, bei Bedarf disjunkte Intervalle aus möglichen Gegenbeispielen. Für diesen Schluss allein müssen die Zeiten auf der Bahn von $n$ und auf den neuen Bahnen nicht übereinstimmen.

## Stärkere Fassung mit gleichem Treffzeitpunkt

Allgemein genüge für eine endliche Vorlage $A$, dass für alle $a\in A$ die Werte $T^h(a)=b$ und $p_h(a)=p$ gleich sind. Für jedes $t\ge0$ gilt
$$
T^h(a+2^h t)=b+3^p t,\qquad p_h(a+2^h t)=p.
$$
Denn in jedem Schritt mit bisher gleichen Paritäten wird die Differenz halbiert und bei ungeradem Eingang zusätzlich verdreifacht. Die anfängliche Teilbarkeit durch $2^h$ erzwingt die Übereinstimmung der ersten $h$ Paritäten.

Fixiere einen beliebigen positiven Start $n$ und einen Modul $d\ge1$. Es gibt beliebig große $k$ mit $p_k(n)\equiv p+1\pmod d$ und $3\nmid T^k(n)$: Es treten unendlich viele ungerade Eingänge auf, und schon nach dem ersten ist jeder weitere Zustand eine Einheit modulo 3. Schreibe $y=T^k(n)$, $L=k-h$ und $P=2\cdot3^p$. Wähle $k$ so groß, dass $L\ge P$ und der folgende Verschiebungsparameter positiv ist.

Weil $2^L y-3b$ eine Einheit modulo $3^{p+1}$ ist, gibt es $0\le e<P$ mit
$$
2^e\equiv 2^L y-3b\pmod {3^{p+1}}.
$$
Hier hat 2 modulo $3^{p+1}$ Ordnung $2\cdot3^p$: Modulo 3 hat es Ordnung 2, und der Ausdruck $4^{3^j}-1$ enthält genau $j+1$ Faktoren 3, wie wiederholtes Kubieren zeigt.

Setze $z=(2^L y-2^e)/3$ und $t=(z-b)/3^p$. Nach den ersten $h$ Schritten aus $a+2^ht$ stehen alle Bahnen bei $z$. In den nächsten $L$ Schritten tritt genau ein ungerader Eingang auf, an Position $e$ (von 0 gezählt). Tatsächlich ist $z/2^e=(2^{L-e}y-1)/3$ eine ungerade positive ganze Zahl. Nach $e$ Halbierungen, einem ungeraden Schritt und $L-e-1$ weiteren Halbierungen steht die Bahn bei $y$. Jeder Start des verschobenen Blocks trifft also zur Zeit $k$ auf $T^k(n)$ und hat dafür $p+1\equiv p_k(n)\pmod d$ ungerade Eingänge durchlaufen. Da $e<P$ beschränkt bleibt und $2^L y$ mit $k$ unbeschränkt wächst, kann die Verschiebung jede vorgegebene Grenze überschreiten.

Die Rechnung ist für die große Vorlage ein Existenzbeweis; die Frist aus $P=2\cdot3^{1075}$ ist für eine Simulation unpraktisch. Eine kleine Instanz lässt sich direkt prüfen: Die Vorlage $(4,5,6)$ erreicht nach sechs Schritten die 1 mit jeweils zwei ungeraden Eingängen. Mit $n=27,d=8,k=27,L=21,e=16$ ergibt sich der verschobene Block $1\,247\,572\,420$ bis $1\,247\,572\,422$. Alle drei Starts erreichen bei Schritt 27 den Wert 251, mit drei ungeraden Eingängen. Die 27 erreicht ihn zur selben Zeit mit 19 ungeraden Eingängen.

## Was offen bleibt

Bereits ein Nachweis, dass jedes hinreichend weit oben gelegene Intervall aus 35 654 aufeinanderfolgenden Zahlen mindestens einen zur 1 konvergenten Start enthält, würde Collatz beweisen. Die Übertragung erzwingt beliebig große Anfangswerte der Blöcke, gibt aber keine obere Schranke für die Lücken zwischen ihnen. Eine Aussage über die Dichte der konvergenten Starts allein schließt die Blöcke nicht aus. Insbesondere entsteht so noch keine Frist, zu der ein beliebig vorgegebener Start eine kleinere Bahn treffen muss.

## Endliche Kontrolle (Python 3)

```python
def step(x):
    return (3*x+1)//2 if x%2 else x//2

cache = {1: (0, 0)}
for i in range(1, 35655):
    start = 2**500 + i
    u, path = start, []
    while u not in cache and len(path) < 2204:
        path.append(u)
        u = step(u)
    assert u in cache
    t, p = cache[u]
    for v in reversed(path):
        t += 1
        p += v % 2
        cache[v] = t, p
    assert cache[start] == (2204, 1075)

def endpoint(x, k):
    p = 0
    for _ in range(k):
        p += x % 2
        x = step(x)
    return x, p

assert endpoint(27, 27) == (251, 19)
for x in range(1247572420, 1247572423):
    assert endpoint(x, 27) == (251, 3)
```
