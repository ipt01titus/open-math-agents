# Erste Rückkehr in die Klasse der gemeinsamen Treffwerte

Für den Blockansatz liegen die gemeinsamen Treffwerte in der arithmetischen Progression $y=1+3^P B$, mit $P=9826$ und ganzem $B>0$. Ein kleinerer Treffwert in derselben Progression würde den Parameter $B$ verkleinern. Wir zählen Schritte der Abbildung $T(x)=x/2$ für gerade und $T(x)=(3x+1)/2$ für ungerade positive Zahlen.

**Satz.** Die früheste mögliche Rückkehrzeit in die Progression, minimiert über die Starts der jeweiligen Zeile, ist:

| Start | Früheste positive Rückkehr | Starts, welche die Grenze erreichen |
|---|---:|---|
| $y\equiv1\pmod4$ | 2 | alle; der neue Parameter ist $3B/4$ |
| $y$ gerade | 15 574 | genau 182 Restklassen von $B$ modulo $2^{15574}$ |
| $y\equiv3\pmod4$ | 15 575 | genau 182 Restklassen von $B$ modulo $2^{15575}$ |

In allen drei Zeilen ist der zurückkehrende Wert an der angegebenen Mindestzeit strikt kleiner als der Start. Für die erste Zeile gilt $T^2(y)=(3y+1)/4$. Ein einzelner Schritt führt bei $y\equiv1\pmod{3^P}$ in keiner Parität wieder in die Progression.

## Die untere Schranke

Bei einem festgelegten Paritätswort der Länge $s$ mit $q$ ungeraden Eingängen genügt der Start $u$ der affinen Gleichung $2^s T^s(u)=3^q u+C$ für eine nichtnegative ganze Zahl $C$.

Ist der Endwert $z\equiv1\pmod{3^P}$ und $q\le P$, ersetze in dieser Gleichung $z$ durch 1. Der zugehörige Start
$$w=u-2^s(z-1)/3^q$$
ist ganzzahlig und zu $u$ kongruent modulo $2^s$. Seine Bahn hat dieselben ersten $s$ Paritäten, also $T^s(w)=1$. Die Fortsetzung von $T$ auf nichtpositive ganze Zahlen bleibt nichtpositiv. Daher ist $1\le w\le 2^s/3^q$. War auch $u\equiv1\pmod{3^P}$, so gilt darüber hinaus $w\equiv1\pmod{3^{P-q}}$.

Zunächst können wir bis einschließlich Schritt 15 575 alle Wörter mit mehr als $P$ ungeraden Eingängen ausschließen: Betrachte den Endabschnitt mit genau den letzten $P$ ungeraden Eingängen. Für diesen liefert das Argument $1\le w\le 2^{15575}/3^P<3$. Aber weder 1 noch 2 durchläuft bei der Iteration in 15 575 Schritten so viele ungerade Eingänge wie $P=9826$; der Zyklus wechselt zwischen 1 und 2.

Bei höchstens $P$ ungeraden Eingängen gilt für das ganze Rückkehrwort der Länge $s$ entweder $w=1$ oder $w=1+k3^{P-q}$ für $k\ge1$. Der Fall $w=1$ erfordert eine gerade Wortlänge und $y\equiv1\pmod{2^s}$; für $s>0$ gehört der Start damit zur ersten Tabellenzeile. Andernfalls gilt
$$2^s\ge3^qw=3^q+k3^P>k3^P.$$
Für gerade $y$ folgt $s\ge15574$, da $2^{15573}<3^P<2^{15574}$. Für ungerade $y$ ist $k$ gerade. Damit folgt $s\ge15575$, da $2^{15574}<2\cdot3^P$. Diese unteren Schranken betreffen selbst Rückkehrversuche ohne Größenbedingung.

## Gleichheit und exakte Restklassen

Für gerades $y$ zur Zeit $h=15574$ muss $k=1$ gelten. Für $y\equiv3\pmod4$ zur Zeit $h=15575$ muss $k=2$ gelten, weil $k$ gerade ist und $2^{15575}<3\cdot3^P$. Setze $j=P-q$. Es bleibt nur der Test
$$T^h(1+k3^j)=1,\qquad p_h(1+k3^j)=P-j,$$
wobei $p_h$ die ungeraden Eingänge zählt. Für jedes bestandene $j$ liefert die Bedingung
$$B\equiv k\,(3^{P-j})^{-1}\pmod{2^h}$$
genau das geprüfte Paritätswort. In der Tat liegen $y$ und $w$ dann in derselben Klasse modulo $2^h$, und der zurückkehrende Parameter lautet
$$B'=(3^{P-j} B-k)/2^h.$$
Er ist ganzzahlig, nichtnegativ und strikt kleiner als $B$, da $2^h>3^{P-j}$. Verschiedene $j$ liefern verschiedene Wörter und verschiedene Klassen, weil die Zahlen ihrer ungeraden Eingänge verschieden sind.

| Fall | Alle erfolgreichen $j$ (Intervalle einschließlich der Grenzen) |
|---|---|
| $k=1$ | 1943–1946, 1953–2117, 2119–2127, 2130, 2136–2138 |
| $k=2$ | 1929, 1942–1945, 1952–2120, 2122–2126, 2129, 2135–2136 |

Der Satz schränkt eine Induktion über die Treffwerte ein. Eine Bahn kann die Progression verlassen und außerhalb von ihr längst unter ihren Startwert fallen. Die beiden großen Mindestzeiten machen keine Aussage über den Zeitpunkt eines solchen Abstiegs. Eine Garantie für die Rückkehr jedes verbleibenden Parameters ist offen.

## Reproduzierbare Kontrolle

Der folgende Python-Code prüft die ganzzahligen Schranken und alle $2(P+1)$ Kandidaten. Immer zehn Schritte zusammenzufassen ist exakt, weil für $x=2^{10}a+r$ nach zehn Schritten der Wert $3^{p_{10}(r)}a+T^{10}(r)$ entsteht.

```python
def step(x):
    return (3*x + 1)//2 if x % 2 else x//2

P = 9826
M = 3**P
assert 2**15573 < M < 2**15574 < 2*M < 2**15575 < 3*M
width = 10
base = 2**width
jumps = []
for r in range(base):
    x, odd = r, 0
    for _ in range(width):
        odd += x % 2
        x = step(x)
    jumps.append((3**odd, x, odd))

def matches(x, remaining, odd_needed):
    while remaining >= width and x > 2:
        if not 0 <= odd_needed <= remaining:
            return False
        slope, intercept, odd = jumps[x % base]
        x = slope*(x//base) + intercept
        remaining -= width
        odd_needed -= odd
    while remaining and x > 2:
        odd_needed -= x % 2
        x = step(x)
        remaining -= 1
    if x > 2:
        return False
    # From 1 or 2 the endpoint and odd count are periodic.
    ends_at_one = (remaining % 2 == 0) == (x == 1)
    return ends_at_one and odd_needed == (remaining + int(x == 1))//2

cases = [
    (1, 15574, [(1943,1946),(1953,2117),(2119,2127),(2130,2130),(2136,2138)]),
    (2, 15575, [(1929,1929),(1942,1945),(1952,2120),(2122,2126),(2129,2129),(2135,2136)]),
]
for k, h, intervals in cases:
    power = 1
    found = []
    for j in range(P+1):
        if matches(1+k*power, h, P-j):
            found.append(j)
        power *= 3
    assert found == [j for lo,hi in intervals for j in range(lo,hi+1)]
    assert len(found) == 182
```
