# Endwerte nach fest vorgegebenen Schrittzahlen

Sei T(x)=x/2 bei geradem x und T(x)=(3x+1)/2 bei ungeradem x. Ein Präfix mit d verkürzten Schritten und p ungeraden Entscheidungen entspricht d+p gewöhnlichen Schritten. Ausgangsmenge sind die Werte X(t)=B+Mt nach dem bereits untersuchten Abstieg im Schritt 644, mit M=3^500, 0<B<M und 3∤B.

**Satz.** Setze F=2·3^500. Für p≥1 und jedes d≥F+4(p−1) ist die Menge der Endwerte T^d(X(t)) über alle t≥0 mit genau p ungeraden Entscheidungen gleich der Menge aller positiven ganzen Zahlen, die teilerfremd zu 3 sind. Bei d≥F+6(p−1) hat jeder dieser Endwerte mindestens 2^(p−1) verschiedene Startparameter. Im Fall p=1 ist d≥F notwendig und hinreichend. Der Satz gilt allgemein für M=3^b, b≥1, mit F=2M.

## Endprogression eines Paritätswortes

Eine Progression D+Qu mit ungeradem Q und 0<D<Q zerfällt beim nächsten Schritt in zwei volle Progressionen. Für jedes Paritätsbit nimmt man das passende x aus {D,D+Q}. Der neue kleinste Wert ist x/2 für ein gerades Bit und (3x+1)/2 für ein ungerades Bit. Er liegt strikt zwischen 0 und dem neuen Modul Q bzw. 3Q, da x≤2Q−1. Die beiden Kinder entsprechen den zwei möglichen Paritäten von u; daher gehen bei weiteren Schritten keine zulässigen Wörter verloren.

Für die Positionen der ungeraden Eingaben 0≤a₁<…<aₚ<d ergibt sich durch Einsetzen

2^d T^d(x)=3^p x+c,  c=Σᵢ 3^(p−i)·2^aᵢ.

Dieses Wort bildet seine Startklasse auf die volle Progression modulo 3^p M ab, deren kleinster positiver Vertreter durch 2^d y≡3^p B+c bestimmt ist. Damit genügt es, die Kongruenz zu lösen, auch wenn der gewünschte tatsächliche Endwert y sehr klein ist. Kein Endwert ist durch drei teilbar, denn beide Schritte erhalten die Teilerfremdheit zu 3.

## Konstruktion für einen beliebigen Zielwert

Setze Q=3^p M und R=(2^d y−3^p B) mod Q; R ist eine Einheit. Für a₁ reserviere die Positionen 0 bis F−1. Für a₂ bis aₚ reserviere danach jeweils vier aufeinanderfolgende Positionen, in aufsteigender Reihenfolge und disjunkt. Wähle die Exponenten vom größten Index zum kleinsten. Um R um eine ternäre Stelle zu reduzieren, wähle a im jeweiligen Block mit 2^a≡R modulo 3, aber 2^a≢R modulo 9. Von vier aufeinanderfolgenden Exponenten haben zwei die richtige Parität; deren Zweierpotenzen unterscheiden sich um den Faktor 4 und damit modulo 9. Mindestens eine ist zulässig.

Ersetze R durch (R−2^a)/3 modulo Q/3 und Q durch Q/3. Dieser Rest ist wieder eine Einheit. Nach p−1 Wahlen bleibt 2^a₁≡R modulo 3M. Die Ordnung von 2 modulo 3M ist F=2M: Aus v₃(4−1)=1 und v₃(z³−1)=v₃(z−1)+1 für z≡1 modulo 3 folgt die volle Ordnung. Damit gibt es im reservierten ersten Block genau ein geeignetes a₁. Die Konstruktion braucht keine Aussage über Konvergenz von Collatz-Bahnen.

Bei Sechserblöcken durchlaufen die Zweierpotenzen modulo 9 alle sechs Einheiten. Jeweils genau zwei Wahlen erfüllen die beiden Bedingungen. Unterschiedliche Wahlen liefern verschiedene Paritätswörter, also verschiedene Starts. Für p=1 ist die Endrestklasse durch die einzelne Potenz 2^a₁ bestimmt. Die d möglichen Positionen decken alle F Einheiten modulo 3M erst ab d=F ab.

## Bedeutung für ein Gegenbeispiel

Jeder konstruierte Start liegt bei X(t)≤2^d y/3^p, weil der additive Term c positiv ist. Wäre y ein Gegenbeispiel, so wären alle konstruierten Starts Gegenbeispiele und träfen y zur selben vorgegebenen Zeit. Insbesondere können wenige ungerade Entscheidungen und eine sehr starke Verkleinerung des Startwerts im Präfix allein die Konvergenz des Endwerts nicht garantieren. Die explizite additive Konstante F ist für M=3^500 enorm.

## Reproduzierbare Kontrolle

Der folgende Python-Code prüft das Verfahren für kleine Moduln auf tatsächlichen positiven Startwerten. Der Beweis darüber trägt die Aussage für beliebige b und p.

```python
def witnesses(B,M,y,p,width):
    F = 2*M
    d = F + width*(p-1)
    Q = M*3**p
    states = [(((1<<d)*y-3**p*B) % Q, [])]
    for i in range(p-1,0,-1):
        next_states = []
        first = F+(i-1)*width
        for R, chosen in states:
            for a in range(first, first+width):
                diff = R-(1<<a)
                if diff % 3 == 0 and diff % 9 != 0:
                    next_states.append(((diff//3) % (Q//3), [a]+chosen))
        states = next_states
        Q //= 3
    starts = set()
    for R, chosen in states:
        a1 = next(a for a in range(F) if pow(2,a,Q)==R)
        pos = [a1]+chosen
        c = sum(3**(p-1-i)*(1<<a) for i,a in enumerate(pos))
        x, rem = divmod((y<<d)-c, 3**p)
        assert rem==0 and x>=B and (x-B)%M==0 and x not in starts
        starts.add(x)
        actual = []
        for i in range(d):
            if x%2:
                actual.append(i)
                x = (3*x+1)//2
            else:
                x //= 2
        assert x==y and actual==pos
    return len(starts)

for M in (3,9,27):
    for B in (1,M-1):
        for p in (1,2,3,4):
            for y in range(1,30):
                if y%3:
                    assert witnesses(B,M,y,p,4)>=1
                    assert witnesses(B,M,y,p,6)==2**(p-1)
```
