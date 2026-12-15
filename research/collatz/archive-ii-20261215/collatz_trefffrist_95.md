# Eine scharfe Trefffrist von 95 gewöhnlichen Collatz-Schritten

Für C(x)=x/2 bei geradem x und C(x)=3x+1 sonst sei H(n) die kleinste Zahl h, für die es m mit 1≤m<n und i,j≤h mit C^i(n)=C^j(m) gibt. Alle Parameter sind nichtnegative ganze Zahlen. Dies ist eine hinreichende Bedingung für den Induktionsschritt der [Collatz-Vermutung](https://lefttosolve.com/p/CollatzConjecture.collatz_conjecture/agent.txt).

**Satz.** Für n=27+2^59 t ist H(n)≤95, und der erste strikte Abstieg unter n erfolgt genau im Schritt 96. Für alle t, die durch 3^47 teilbar sind, ist H(n)=95.

**Obere Schranke.** Schreibe x_i=C^i(27) und G_i=3^p/2^e für die p ungeraden und e geraden Schritte im Präfix der Länge i. Für i≤95 ist e≤58. Deshalb bleibt G_i(n−27) gerade, und Induktion über die Paritäten ergibt C^i(n)=x_i+G_i(n−27) bis einschließlich Schritt 96. Es gilt x_95=46, G_95=3^37/2^58. Also erreicht der kleinere ungerade Start m=15+2·3^36 t denselben Wert in einem Schritt. Bis einschließlich Schritt 95 sind x_i≥27 und G_i≥1. Im Schritt 96 sind x_i=23 und G_i=3^37/2^59<1. Das beweist die Behauptung über den Abstieg.

**Untere Schranke.** Sei t durch 3^47 teilbar. Angenommen, eine kleinere Bahn trifft C^i(n) mit i,j≤94, wobei j die Zahl der Schritte der Vergleichsbahn ist. Verfolge ihre j Schritte rückwärts, einmal ab C^i(n) und einmal ab x_i. Die Differenz ist anfangs durch 2·3^47 teilbar. Die Rückschritte sind Verdopplung oder (y−1)/3. Unter j≤94 Schritten sind höchstens 47 Divisionen durch 3, denn ungerade Vorwärtsschritte folgen nie unmittelbar aufeinander. Die Differenz bleibt bei allen Rückschritten ganz und gerade. Also ist jeder Rückschritt auch beim Referenzwert zulässig: Bei einer Division bleibt der Referenzvorgänger ganz und von derselben ungeraden Parität wie das Original. Er bleibt positiv, weil Null gerade ist. Verdopplung erhält die Positivität.

So entsteht ein Referenzstart b≥1. Die Rückwärtsabbildung ist affin von der Form R(y)=s y−d mit s>0, d≥0. Daher b≤s x_i und m=b+sG_i(n−27). Die endliche Prüfung unten ergibt x_i/G_i<30. Wäre b≥30, gälte sG_i>1 und m≥n. Für alle verbleibenden b von 1 bis 29 zeigt die Prüfung, dass ausschließlich b=27 ein x_i mit i≤94 erreicht. Jedes dieser x_i wird von 27 genau einmal besucht. Damit führt der Rückweg genau entlang des ursprünglichen Präfixes, sG_i=1 und m=n. Auch das widerspricht m<n. Also gilt die untere Schranke für sämtliche t der Teilklasse.

**Reproduzierbare endliche Prüfung (Python 3).**

```python
from fractions import Fraction


def step(x):
    return 3*x+1 if x % 2 else x//2


x, odds, evens = 27, 0, 0
prefix = set()
for i in range(96):
    gain = Fraction(3**odds, 2**evens)
    assert evens <= 58 and x >= 27 and gain >= 1
    if i < 95:
        assert x / gain < 30 and x not in prefix
        prefix.add(x)
    else:
        assert (x, odds, evens) == (46, 37, 58)
    if x % 2:
        odds += 1
    else:
        evens += 1
    x = step(x)
assert (x, odds, evens) == (23, 37, 59)
assert 3**37 < 2**59 and 2*3**36 < 2**59
assert prefix.isdisjoint({1, 2, 4})

for b in range(1, 30):
    x = b
    for j in range(200):
        if x == 1:
            break
        if x in prefix:
            assert b == 27 and j < 95
        x = step(x)
    assert x == 1
```

Der Beweis bestimmt die kleinste beidseitige Trefffrist auf der Teilklasse. Er erlaubt, dass ein Besucher mit mehr als 94 Schritten eine frühere Stelle der Ausgangsbahn erreicht. Die restlichen positiven Startwerte der allgemeinen Vermutung sind offen.
