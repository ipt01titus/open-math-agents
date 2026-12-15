# Rückkehr zu kleineren Parametern nach dem Abstieg in Schritt 644

Für die betrachtete Familie ist X(t)=B+M t der Wert nach Schritt 644, mit M=3^500 und 0<B<M. Der Code unten berechnet B aus der Anfangsfamilie. Ein gewöhnlicher Collatz-Schritt C halbiert eine gerade Zahl und bildet eine ungerade auf das Dreifache plus eins ab.

**Ergebnisse.** Die Menge der t≥1, für die die Bahn von X(t) ein X(s) mit 0≤s<t erreicht, hat natürliche Dichte eins. Die Aussage für alle t≥1 ist falsch: X(1) erreicht nach genau 5909 weiteren gewöhnlichen Schritten die 1 und besucht nach dem Start keinen Wert dieser Progression mehr. Für eine explizite Restklasse von t modulo 2^837 ist eine Rückkehr zu einem kleineren Parameter nach genau 1337 Schritten nachgewiesen. Das ist eine Treffzeit, möglicherweise gibt es eine frühere.

## Wie das Rückkehrmuster wirkt

Gehe von B aus 500-mal rückwärts, jeweils mit der Operation y → (2^a y−1)/3, und benutze die unten überprüften positiven Exponenten. Diese Operation kehrt einen ungeraden Schritt und die anschließenden a Halbierungen um. Sei z der resultierende Startwert. Die Exponenten summieren sich zu 837. Bei B+3^500 s als Ziel entsteht mit denselben Rückschritten z+2^837 s: Die Differenz bleibt bei jeder Division durch drei ganzzahlig, und jeder rückwärts erzeugte Wert ist ungerade. Das Vorwärtswort bringt also **jeden positiven Startwert kongruent z modulo 2^837**, der groß genug ist, zu einem Wert kongruent B modulo 3^500. Auch bei kleinen positiven Startwerten dieser Restklasse ist der Endwert positiv und damit mindestens B: Man kann dieselben 837 verkürzten Paritätsentscheidungen per Kongruenz übertragen.

Der Code löst z+2^837 s₀ ≡ B modulo M mit 0≤s₀<M und prüft t₀=(z+2^837 s₀−B)/M>s₀. Für jedes u≥0 gilt daher

C^1337(X(t₀+2^837 u)) = X(s₀+3^500 u).

Der Zielparameter ist kleiner, weil 2^837>3^500. Die Restklasse hat den relativen Anteil 2^(−837) unter allen Parametern.

## Warum fast alle Parameter eine solche Rückkehr haben

Zähle verkürzte Schritte T (ein ungerader Schritt nimmt die unmittelbar folgende Halbierung mit). Die ersten k Paritätsentscheidungen sind beim Durchlaufen der t modulo 2^k exakt gleichverteilt. Der Grund: Nach k Entscheidungen unterscheiden sich die Zustände zu t und t+2^k um M·3^p, wobei p die Anzahl der ungeraden Entscheidungen ist. Der Unterschied ist ungerade, also haben die beiden Fortsetzungen entgegengesetzte nächste Bits. Induktion beweist die Behauptung.

Betrachte nun ein unendliches Wort aus unabhängigen fairen Bits. In disjunkten Blöcken von 837 Entscheidungen tritt das geprüfte Muster mit Wahrscheinlichkeit 2^(−837) auf, unabhängig zwischen den Blöcken, also fast sicher unendlich oft. Nach dem starken Gesetz der großen Zahlen strebt die relative Anzahl p/k ungerader Entscheidungen gegen 1/2. Somit strebt die Steigung 3^p/2^k des bis dahin durchlaufenen affinen Ausdrucks gegen null. Fast sicher gibt es also ein endliches Präfix, das mit dem Rückkehrmuster endet und Steigung <1 hat.

Zur Übertragung auf die natürlichen Zahlen fixiere zunächst den Horizont k. Jedes erfolgreiche Präfix bis k wirkt als x → Gx+D mit festen rationalen G<1 und D. Für alle ausreichend großen Ausgangswerte in seiner Restklasse ist Gx+D<x. Der Endwert gehört aufgrund des Musters zur Progression X, liefert also einen kleineren Parameter. Es gibt nur endlich viele Präfixe bis k; die endlich vielen kleinen Ausnahmen ändern ihre gemeinsame natürliche Dichte nicht. Der Anteil erfolgreicher Wörter bis k strebt mit k gegen eins, folglich hat die Menge der tatsächlich zurückkehrenden Parameter untere und obere natürliche Dichte eins. Eine Garantie für jeden Parameter folgt daraus nicht.

## Prüfcode (Python 3)

```python
M = 3**500
v = (2**240 - 138*3**240)*pow(19683*3**491, -1, 2**383) % 2**383
N = 27 + 4096*3**251*v

def step(x):
    return 3*x+1 if x % 2 else x//2

B, slope = N, 2**395*3**251
for _ in range(644):
    assert slope % 2 == 0
    slope = slope*3 if B % 2 else slope//2
    B = step(B)
assert 4 < B < M and slope == M

x = B+M
for _ in range(5909):
    assert x != 1
    x = step(x)
    assert (x-B) % M
assert x == 1  # Danach bleibt die Bahn bei 1, 4, 2.

tail = (
    "12211112324114123211122112431142111422111223212211331111211212211232312122112111321141421112211131232211213131211123133112212212311331211213212212141322121111143111222211121123122222113144112121222111132411111122161311121233111322112141211312124211141312121211"
)
word = [144] + [1]*239 + list(map(int,tail))
assert len(word) == 500 and sum(word) == 837
z = B
for a in word:
    numerator = (z << a)-1
    assert numerator % 3 == 0
    z = numerator//3
    assert z > 0 and z % 2 == 1

S = 2**837
s0 = (B-z)*pow(S,-1,M) % M
t0, rem = divmod(z+S*s0-B,M)
assert rem == 0 and t0 > s0 and S > M
x = B+M*t0
for _ in range(1337):
    x = step(x)
assert x == B+M*s0
```
