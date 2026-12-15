# Unendlich viele konvergente Bahnen ohne Rückkehr nach Schritt 644

Sei C der gewöhnliche Collatz-Schritt. Für die untersuchte Familie lauten die Werte nach 644 Schritten X(t)=B+Mt für t≥0, M=3^500 und 0<B<M. Der Prüfcode berechnet B aus der Anfangsfamilie. Wichtig ist hier nur B≡1807 modulo P=2187.

**Satz.** Es gibt ein c>0, so dass für alle hinreichend großen T mindestens c·T^(1/4) Parameter 1≤t≤T beide Eigenschaften haben:

1. Nach dem Start X(t) besucht die Bahn niemals wieder die Progression B modulo M.
2. Sie erreicht die 1 in höchstens 9·log₂(X(t)) gewöhnlichen Schritten ab X(t).

## Ein Baum, dessen Bahnen die größere Restklasse meiden

Die Wurzel ist die ungerade Zahl 5. Ihre Bahn 5,16,8,4,2,1 und der anschließende Zyklus meiden 1807 modulo P. Zu einem ungeraden Knoten x≥5 bilden wir Kinder y=(2^a x−1)/3 mit 2≤a≤32. Wir behalten einen Übergang nur, wenn y ganz ist, die Zwischenwerte 2x,4x,…,2^a x sämtlich die Klasse 1807 meiden und y in einer unten bestimmten Menge S von Restklassen modulo P liegt. Vorwärts benötigt y genau a+1 Schritte bis x; x ist sein nächster ungerader Wert. Daher hat jeder Knoten höchstens einen Elternknoten. Alle Kinder sind strikt größer als ihre Eltern. Jede so erzeugte Bahn führt zur 1 und meidet die ganze Zeit 1807 modulo P.

Der endliche Test berechnet S durch sukzessives Entfernen von Klassen. Für **jede** Zahl x in einer Klasse von S garantieren die zulässigen Exponenten die Abschätzung

Σ (3/2^a)^(1/4) ≥ 1.

Dazu genügen pro Klasse die drei Hebungen modulo 3P. Diese bestimmen den Rest von y modulo P nach der Division durch 3. Jede vierte Wurzel wird nach unten auf ein ganzzahliges Vielfaches von 1/100000 gerundet. Die Rechnung ergibt eine stabile Menge mit 1441 Klassen einschließlich der Klasse von 5.

Da y<2^a x/3, ist die Summe der Gewichte y^(−1/4) der Kinder mindestens x^(−1/4). Schneide jeden Pfad beim ersten x≥R ab (R>5). Der so entstehende Baum ist endlich: Bei jedem Übergang wächst der Wert mindestens um den Faktor 19/15. Die verschiedenen Endknoten liegen zwischen R und KR mit K=2^32/3. Ihre Gesamtgewichtssumme ist mindestens 5^(−1/4). Jeder trägt höchstens R^(−1/4) bei, daher gibt es mindestens (R/5)^(1/4) verschiedene Endknoten.

## Genau ein Besuch in der Zielprogression

Alle Baumknoten sind ungerade und teilerfremd zu 3. Für jeden solchen Knoten x wähle den kleinsten Exponenten e≥0 mit 2^e x≡B modulo M. Er existiert und liegt unter F=2·3^499, denn 2 erzeugt die Einheiten modulo 3^500. Letzteres folgt aus v₃(4−1)=1 und v₃(u³−1)=1+v₃(u−1) für u≡1 modulo 3. Da x selbst 1807 modulo P meidet, ist e>0. Die Zahl 2^e x gehört zur Progression X(t), weil B ihr kleinster positiver Vertreter ist. Beim Halbieren bis x kommt wegen der Minimalität von e kein weiterer Progressionswert vor. Danach vermeidet die ganze Bahn sogar die Klasse 1807 modulo P. Unterschiedliche Knoten ergeben unterschiedliche X(t), weil x der ungerade Teil von X(t) ist.

Setze R=MT/(K·2^F). Für hinreichend großes T ist R>5. Sämtliche Endknoten des abgeschnittenen Baums liefern X(t)≤MT und damit t≤T. Selbst nach Abzug eines möglichen Parameters t=0 ergibt sich die Untergrenze (R/5)^(1/4)−1. Die enorme Konstante 2^F beschränkt den praktischen Nutzen dieser asymptotischen Abschätzung.

## Frist bis zur 1

Für x≥5 und a≥2 gilt y/x≥(19/60)2^a. Bei a=2 ist (19/15)^9>2^3, und jedes Erhöhen von a um eins multipliziert die neunte Potenz der unteren Schranke mit 2^9. Somit kostet jeder Rückwärtszweig bei Vorwärtsdurchlauf a+1≤9·log₂(y/x) gewöhnliche Schritte. Durch Summieren entlang des eindeutigen Wegs zu 5 erhält man ab 2^e x insgesamt höchstens e+9·log₂(x/5)+5≤9·log₂(2^e x) Schritte.

## Exakter endlicher Test (Python 3)

```python
from math import isqrt

P = 3**7
scale = 100000
v = (2**240 - 138*3**240)*pow(19683*3**491, -1, 2**383) % 2**383
B = 27 + 4096*3**251*v
for _ in range(644):
    B = 3*B+1 if B%2 else B//2
bad = B % P
assert 0 < B < 3**500 and bad == 1807
weight = {a: isqrt(isqrt(3*scale**4 // 2**a)) for a in range(2,33)}
for a,w in weight.items():
    assert w**4 * 2**a <= 3*scale**4 < (w+1)**4 * 2**a

def capacity(x, allowed):
    total = 0
    z = x
    for a in range(1,33):
        z *= 2
        if z % P == bad:
            break
        if a >= 2 and z % 3 == 1 and (z-1)//3 % P in allowed:
            total += weight[a]
    return total

S = {r for r in range(P) if r%3 and r!=bad}
while True:
    kept = {r for r in S if all(capacity(r+j*P,S) >= scale for j in range(3))}
    if kept == S:
        break
    S = kept
assert len(S) == 1441 and 5 in S
assert (19**9) > 8*(15**9)
print(len(S), min(capacity(r+j*P,S) for r in S for j in range(3)))
```

Der Satz beweist Konvergenz für eine explizit konstruierbare Teilmenge der Ausnahmen. Die Konvergenz aller anderen Ausnahmen bleibt offen.
