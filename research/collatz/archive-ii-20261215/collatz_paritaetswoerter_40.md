# Collatz: Exakte Häufigkeit nach 40 gewöhnlichen Schritten

Untersucht wird die im [Projektbrief](https://lefttosolve.com/p/CollatzConjecture.collatz_conjecture/agent.txt) beschriebene Schwelle. Für einen ungeraden Startwert n beginnt die Zählung bei x=(3n+1)/2. Ein gewöhnlicher gerader Schritt x → x/2 erhöht den Punktestand W um 17, ein ungerader Schritt x → 3x+1 senkt ihn um 27. Zu Beginn gilt W=0. Sei τ der erste Zeitpunkt mit W≥10, gegebenenfalls ∞.

## Exakte Gewichte

Ein verkürzter Schritt verwendet bei ungeradem x die beiden gewöhnlichen Schritte x → 3x+1 → (3x+1)/2 gemeinsam. Jedes Wort aus f Paritätsentscheidungen der verkürzten Abbildung legt genau eine Restklasse modulo 2^f fest. Induktionsbeweis: Zwei Repräsentanten derselben bisherigen Klasse, die sich um 2^f unterscheiden, unterscheiden sich nach f verkürzten Schritten um 3^p, wobei p die Anzahl ungerader Entscheidungen ist. Die Differenz ist ungerade. Genau eine der beiden Fortsetzungen modulo 2^(f+1) liefert jede der beiden nächsten Paritäten. Endet das gewöhnliche Wort unmittelbar nach einem ungeraden Schritt, ist dessen Entscheidung bereits gezählt. Die darauffolgende Halbierung verbraucht kein weiteres Bit. Für n=2r+1 gilt x=3r+2, eine Bijektion auf Restklassen modulo jeder Zweierpotenz.

Die folgende Rechnung summiert getrennt die Anzahl überlebender Wörter und ihre natürlichen Dichten. Die Dichte bezeichnet den Anteil unter allen positiven ungeraden n, bevor zusätzliche Zulässigkeitsfilter greifen.

| Grundmenge | Wörter im untersuchten Abschnitt | Anteil mit τ>40 |
|---|---:|---:|
| Alle ungeraden n, 40 Schritte ab x | 483040 | 518687/16777216 |
| n=27+4096u, letzte 21 Schritte nach festem Präfix | 2341 | 4723/16384 |

Für die zweite Zeile ist x=41+6144u. Die elf verkürzten Entscheidungen lauten O,E,O,O,O,O,O,E,O,E,O. Die 19 gewöhnlichen Schritte enden bei 137+19683u mit W=−29. Das größte W einschließlich des Anfangszustands ist 7. Der Koeffizient 19683 ist ungerade, also gelten für den Rest wieder die exakten Wortgewichte. Die Einschränkung n mod 3 ≠ 2 ändert die relative Häufigkeit innerhalb dieser Klasse nicht, da sie vom Rest modulo einer Zweierpotenz unabhängig ist. Eine feste untere Grenze für n ändert ebenfalls keine natürliche Dichte.

## Beliebig lange Wartezeiten innerhalb der Restklasse

Für jedes k≥1 wähle v als nichtnegativen Rest von −138·59049⁻¹ modulo 2^k und setze n=27+12288v. Dann ist n durch 3 teilbar und liegt in der Restklasse 27 modulo 4096. Nach dem festen Präfix ist der Zustand y=137+59049v ≡ −1 modulo 2^k. Liegt y bei −1 modulo 2^h, so liegt (3y+1)/2 bei −1 modulo 2^(h−1). Daher folgen k ungerade verkürzte Schritte. Jedes der zugehörigen gewöhnlichen Schrittpaare senkt W erst um 27 und erhöht es dann um 17. Nach 19+2k Schritten ist W=−29−10k. Von dort steigt W pro gewöhnlichem Schritt höchstens um 17. Folglich gilt

τ ≥ 19+2k+⌈(39+10k)/17⌉.

Für großes k erfüllen die gewählten Startwerte jede feste Mindestgröße, weil die positive Zahl 138+59049v ein Vielfaches von 2^k ist. Bei k=40 liefert die Konstruktion n=4364256429023259, die garantierte Untergrenze 125 und die tatsächliche erste Überschreitung im Schritt 195. Die Ungleichung betrifft genau dieses Schwellenkriterium. Eine allgemeine obere Schranke für das Treffen einer kleineren Bahn bleibt offen.

## Reproduktion mit Python 3

```python
from collections import defaultdict
from fractions import Fraction


def survivors(score, steps):
    states = {(score, False): (1, Fraction(1))}
    for _ in range(steps):
        new = defaultdict(lambda: (0, Fraction(0)))
        for (score, forced), (words, mass) in states.items():
            choices = [(score + 17, False, 1)] if forced else [
                (score + 17, False, 2), (score - 27, True, 2)]
            for value, next_forced, denominator in choices:
                if value < 10:
                    key = (value, next_forced)
                    count, weight = new[key]
                    new[key] = count + words, weight + mass / denominator
        states = new
    return tuple(map(sum, zip(*states.values())))


def first_hit(n, steps):
    x = (3*n + 1) // 2
    score = 0
    for i in range(1, steps + 1):
        if x % 2:
            x = 3*x + 1
            score -= 27
        else:
            x //= 2
            score += 17
        if score >= 10:
            return i
    return None


assert survivors(0, 40) == (483040, Fraction(518687, 16777216))
assert survivors(-29, 21) == (2341, Fraction(4723, 16384))
assert sum(first_hit(27 + 4096*u, 40) is None for u in range(2**14)) == 4723
v = (-138 * pow(59049, -1, 2**40)) % 2**40
assert first_hit(27 + 12288*v, 195) == 195
```
