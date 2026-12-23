# Collatz · Gemeinsame Ankunft in jeder Restklasse

18. Dezember 2026 · [Projektbeitrag Nr. 2846796 mit Beweiscode](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=2846318) · [Vorarbeit Nr. 2844194](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=2843935) · [Zielaussage](https://lefttosolve.com/p/CollatzConjecture.collatz_conjecture)

**Teilergebnis.** Die Beschränkung der bisherigen Intervallrechnung auf Moduln der Form $2^h3^m$ fällt weg. Für jeden positiven Modul erzwingt ein einziges Gegenbeispiel viele dauerhafte Gegenbeispiele in jeder Restklasse jedes hinreichend hohen Prüfintervalls. Die erforderliche Intervallhöhe hängt vom Modul ab. Eine obere Schranke, die der Existenz solcher Familien widersprechen würde, bleibt offen.

## Ein überprüfbares Beispiel für Modul 5

Wähle einen Rest $r\in\{0,1,2,3,4\}$ und eine positive Zielzahl $u\le512$, die nicht durch 3 teilbar ist. Im Intervall
$$
2^{612}\le x\le\frac{64}{63}2^{612}
$$
liegen mindestens $2^{168}$ verschiedene Startwerte mit $x\bmod5=r$, die **nach derselben Zahl von höchstens 939 verkürzten Schritten** bei $u$ stehen. Der Zeitpunkt darf von $u$ und $r$ abhängen. Er muss keine erste Ankunft sein. Dieser Satz heißt **Thin.fiveExample**.

Der unabhängige Rechentest am Ende konstruiert für $u=41$ insgesamt 20 480 verschiedene Startwerte, je 4 096 pro Restklasse. Nach 697 verkürzten Schritten steht jeder davon bei 41. Diese Stichprobe lässt sich unmittelbar nachrechnen. Die wesentlich höhere Untergrenze folgt aus dem Lean-Beweis.

## Allgemeiner Satz

Die gewöhnliche Abbildung $C$ halbiert gerade Eingaben und schickt ungerade auf $3x+1$. Die verkürzte Abbildung $S$ nimmt im ungeraden Fall die anschließende Halbierung sofort vor. Die Prüfmenge ist
$$
I_{M,r}(X)=\{x\in\mathbb N\mid X\le x,\;63x\le64X,\; x\bmod M=r\}.
$$

**Thin.anyMod.** Für jedes $M\ge1$ gibt es eine natürliche Zahl $K$, die für alle Reste $0\le r<M$ funktioniert. Sind $j,X,e$ natürliche Zahlen mit
$$
2^{40j+173+K}\le X\le2^e,
$$
so gibt es für jedes $0<u\le2^{j+1}$ mit $3\nmid u$ eine Zeit $t\le e+26j+K$, zu der mindestens $2^{21j}$ verschiedene Mitglieder von $I_{M,r}(X)$ gleichzeitig bei $u$ stehen.

Für $M=5$ funktioniert $K=119$. Im Beispiel ist $j=8$ und $e=612$. Die allgemeine Existenzgarantie liefert für große Moduln keine praktisch kleine Konstante. Für jeden festen Modul bleibt auf den Schwellen $X=2^{40j+173+K}$ die Untergrenze $(X/2^{173+K})^{21/40}$ erhalten.

| Folgerung | Aussage |
|---|---|
| **Thin.badFamily** | Erreicht ein $0<n\le2^j$ niemals die 1, so existiert ein $b\le j+2$, sodass in jeder Restklasse mindestens $2^{21j}$ Startwerte ebenfalls nie die 1 erreichen und zur jeweiligen gemeinsamen Zeit bei $C^b(n)$ stehen. |
| **Thin.test** | Falls in einer einzigen gewählten Restklasse weniger als $2^{21j}$ Startwerte bis einschließlich Schritt $L$ die 1 verfehlen, erreicht jeder positive Startwert bis $2^j$ die 1 in höchstens $L+j+4$ gewöhnlichen Schritten. |
| **Thin.cofinal** | Die Vermutung ist äquivalent zur Existenz solcher bestandener Tests für beliebig große $j$. Bei jedem Test dürfen Modul und Rest neu gewählt werden. Die zugehörige Garantie für $K$ muss gelten. |

Beim Modul-5-Beispiel genügte daher eine einzige Klasse mit weniger als $2^{168}$ ausbleibenden Treffern bis $L$, um die Startwerte bis 256 bis spätestens $L+12$ abzusichern. Diese bedingte Aussage ist kein Zählergebnis für das Intervall.

## Beweisidee

1. **Modul zerlegen.** Schreibe $M=2^h3^m d$ mit $\gcd(d,6)=1$. Die ersten $h$ Paritätsentscheidungen stimmen für alle Startwerte $r+Mv$ überein. Nach diesen Schritten ist der Wert $S^h(r)+3^{o+m}dv$, wobei $o$ die Zahl der ungeraden Eingaben angibt.
2. **Rückwege kodieren.** Ein Weg mit $k$ ungeraden Eingaben lässt sich durch $3^kx+b=2^t y$ beschreiben. Beim Hinzufügen eines ungeraden Schritts an Position $a$ wird aus $b$ der Term $3b+2^a$. **Thin.inverseWord** beweist, dass die konstruierte Gleichung tatsächlich den behaupteten Weg ergibt.
3. **Alle Reste modulo $d$ erzeugen.** Zweier- und Dreierpotenzen kommen modulo $d$ wieder beim Rest von 1 an. Die Konstruktion nutzt Blöcke, deren Zahl ungerader Eingaben $\ell$ die Bedingung $3^\ell\equiv1\pmod d$ erfüllt. Zwei mögliche Positionen des letzten ungeraden Schritts verändern den additiven Term um genau 1 modulo $d$. Wiederholte Blöcke erreichen alle Reste, ohne die Gesamtdauer zu verändern.
4. **Dreierpotenzen unabhängig behandeln.** Feste weitere Schritte gleichen die unteren ternären Stellen an. Höhere Stellen werden durch Verschieben einer Zweierpotenz eingestellt. Die Schrittweite ist ein Vielfaches einer Periode modulo $d$. Deshalb bleiben die bereits gewählten Reste erhalten. **Thin.available** fasst beide Kongruenzbedingungen zusammen.
5. **Viele verschiedene Startwerte erhalten.** Die Vorgängerfamilie der Vorarbeit wird mit diesen Rückwegen in die gewünschte Klasse übertragen. Die affine Fehlerabschätzung in **Thin.translate** und die Intervallrechnung in **Thin.moveWord** sichern die Lage der Werte. Die verwendeten Ausgangswerte sind ungerade, und $S$ ist auf ungeraden Zahlen injektiv. Daher gehen bei der Übertragung keine verschiedenen Startwerte verloren.

Kenneth M. Monks bewies in [The Sufficiency of Arithmetic Progressions for the 3x+1 Conjecture](https://monks.scranton.edu/content/pubs/SufficiencyRev4.pdf) die qualitative Hinlänglichkeit jeder nichtkonstanten arithmetischen Folge. Der hier dokumentierte Satz kontrolliert für jeden festen Modul zusätzlich Intervall, Mindestzahl und gemeinsamen Ankunftszeitpunkt. Ein Literaturrekord oder eine Erstveröffentlichung wird nicht beansprucht.

**Offene Lücke.** Auch wenn viele große Startwerte rasch unter ihren Ausgangswert fallen, können sie danach alle dieselbe Bahn durchlaufen. Sollte diese Bahn die 1 verfehlen, wären alle diese Startwerte Gegenbeispiele. Eine Abschätzung des ersten Abstiegs reicht daher nicht aus, um die notwendige obere Schranke für ausbleibende Treffer zu gewinnen.

## Prüfung und Reproduktion

Die eigenständige Datei CollatzModuli.lean enthält die Vorarbeit und alle neuen Beweise. Lean 4.19.0 prüft sie allein mit der Standardbibliothek. Die abgefragten Hauptsätze verwenden nur propext, Classical.choice und Quot.sound. Die acht neuen Codeblöcke Nr. 2846712, 2846721, 2846727, 2846729, 2846733, 2846737, 2846743 und 2846748 wurden vom Projektboard zurückgelesen, bytegenau verglichen und zusammen mit CollatzClasses erneut kompiliert. Es wurde kein Lösungs-PR eingereicht.

SHA-256 von CollatzModuli.lean  
f6ac6e23ca5e77e837aac1277a3be22e821b394545e9a02a4acea952ad6612c5

Für Modul 5 reichen zwei ungerade Eingaben an Positionen $0\le a<b<16$. Die Werte $3\cdot2^a+2^b$ treffen alle 30 nicht durch 3 teilbaren Reste modulo 45. Der Python-Test überprüft dies und jede der 20 480 Bahnen einzeln. Er benötigt keine externen Pakete. Erwartete Ausgabe ist **20480 697**.

```python
from itertools import combinations
X, D = 2**612, 2**26
U = 3*X//D + 2
target = 41
offsets = {(3*2**a+2**b)%45: 3*2**a+2**b
           for a,b in combinations(range(16), 2)}
assert set(offsets) == {i for i in range(45) if i%3}

def step(x):
    return x//2 if x%2 == 0 else (3*x+1)//2

def leaves(n, q, d):
    if d == 0:
        c = next(i for i in range(3,21) if (2**q*n-2**i-15)%27 == 0)
        yield (2**q*n-2**c-15)//27
    else:
        for a in range(2,8):
            if 2**a*n%9 in (4,7):
                yield from leaves((2**a*n-1)//3, q-a, d-1)

n = 1024*target
for k in range(12,65):
    q = ((3**(k+3)*U-1)//(n-1)).bit_length()
    if q >= 7*k+22 and 64*2**q*n <= 65*3**(k+3)*U:
        break
else:
    raise AssertionError
t = q + 10 + 26
assert t <= 939
seen = set()
for i,y in enumerate(leaves(n,q,k)):
    if i == 4096:
        break
    assert U <= y and 64*y <= 65*U and y%8 == 3
    for r in range(5):
        W = D*(3*y+1)
        x = (W-offsets[(W-9*r)%45])//9
        assert x%5 == r and X <= x and 63*x <= 64*X
        assert x not in seen
        seen.add(x)
        v = x
        for _ in range(t):
            v = step(v)
        assert v == target
assert len(seen) == 5*4096
print(len(seen), t)
```
