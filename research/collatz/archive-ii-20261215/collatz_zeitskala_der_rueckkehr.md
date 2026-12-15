# Zeitskalen für Rückkehr nach Schritt 644

Sei X(t)=B+Mt der bereits erreichte Wert der speziellen Collatz-Familie nach 644 gewöhnlichen Schritten, M=3^500, 0<B<M. Alle folgenden Fristen beginnen bei X(t). Ein gewöhnlicher Schritt C halbiert gerade Zahlen und schickt ungerade auf 3x+1. Ein verkürzter Schritt S halbiert nach einem ungeraden Schritt sofort.

**Zwei Schranken.** Der obere natürliche Dichteanteil der Parameter t mit irgendeiner erneuten Begegnung mit B modulo M innerhalb von 10^60 gewöhnlichen Schritten ist kleiner als 3·10^(−8). Andererseits: Bis zur gewöhnlichen Frist ⌊8⌊log₂ t⌋/5⌋ kehren alle bis auf O(U^(1−δ)) der Parameter 1≤t≤U zu einem kleineren Familienparameter zurück, mit δ=2^(−848). Die zweite Schranke ist asymptotisch und praktisch sehr schwach.

## Eine Obergrenze für frühe Treffer

In den ersten k verkürzten Schritten sind die Paritätswörter beim Durchlaufen eines vollständigen Intervalls von Parametern modulo 2^k exakt gleichverteilt. Denn die Differenz der Bahnwerte von t und t+2^k beträgt nach k Entscheidungen M·3^p mit p bisherigen ungeraden Entscheidungen. Sie ist ungerade. Genau eine der beiden Fortsetzungen hat die nächste Parität 1. Dies beweist die Behauptung induktiv. Für ein festes Wort ist die Endrestklasse modulo M ebenfalls bestimmt, da X(t)≡B und 2 modulo M invertierbar ist.

Für einen vorgegebenen Endrest y modulo 3^500 und 1≤r≤500 ist die Wahrscheinlichkeit des Treffers nach k verkürzten Schritten höchstens

P(Bin(k,1/2)<r) + (2/3)^r.

Zur Begründung lies das faire Wort von hinten, gegebenenfalls durch unabhängige Bits verlängert. Hat das Originalwort mindestens r Einsen, müssen die ersten r von hinten gelesenen ungeraden Rückschritte zulässig sein. Vor dem jeweils nächsten ungeraden Schritt stehen g gerade Rückschritte mit Wahrscheinlichkeit 2^(−g−1) für g≥0. Der Rückschritt ist nur möglich, wenn 2^g y≡2 modulo 3. Ist y durch 3 teilbar, ist er unmöglich. Andernfalls ist eine Parität von g vorgeschrieben und ihre Wahrscheinlichkeit ist höchstens 2/3. Nach einem zulässigen Schritt ist der neue Zielrest (2·2^g y−1)/3 modulo der nächstkleineren Dreierpotenz bestimmt. Unabhängigkeit der aufeinanderfolgenden geometrischen Lücken ergibt die Schranke. Hier wird keine Unabhängigkeit zwischen verschiedenen Treffzeitpunkten angenommen.

Aus dem vorigen Ausschluss folgt: Die ersten 405 gewöhnlichen Schritte enthalten keinen erneuten Besuch von B modulo M. Kurzbeweis: Schreibe d=2^382 und A=(138·3^240−2^240)/2, dann dB≡A modulo M mit A ungerade. Ein Wort mit e Halbierungen und p ungeraden Schritten wirkt als (3^p x+c)/2^e. Die i-te ungerade Entscheidung trägt zu c höchstens 2^(e−p+i)·3^(p−i) bei, weil nach ihr noch mindestens p−i Halbierungen nötig sind. Folglich c<2^(e+p+1). Bei Rückkehr und e+p≤405 wären die beiden positiven Zahlen 3^p A+dc und 2^e A kongruent modulo M und beide kleiner als M (unten geprüft). Gleichheit ist bei e>0 durch die Parität ausgeschlossen, bei e=0 durch den einen nichtleeren ungeraden Schritt.

Ein gewöhnlicher Treffer bis H ist entweder ein verkürzter Endpunkt mit Rest B oder die Zwischenzahl vor der erzwungenen Halbierung, deren verkürzter Endpunkt Rest B/2 modulo M hat. Für beide Fälle liegt der verkürzte Index k zwischen 203 und H. Setze r=min(500,⌊k/4⌋). Mit a=2/3^(3/4) ist die Binomialschwanzwahrscheinlichkeit höchstens a^k, durch Markov angewandt auf 3^(−Bin(k,1/2)). Summieren über beide Endreste liefert als obere Schranke

2 a^203/(1−a) + 2 Σ_{k=203}^{1999} (2/3)^⌊k/4⌋ + 2 H (2/3)^500.

Für H=10^60 ist dies kleiner als 3·10^(−8).

## Eine parameterabhängige obere Frist

Das unten geprüfte Wort W aus 837 verkürzten Entscheidungen (500 ungerade) endet unabhängig vom Anfangsrest modulo M immer in B modulo M, sobald seine Paritätsentscheidungen tatsächlich auftreten. Die Rückrechnung von B liefert einen positiven Start z; die Rückrechnung von B+M s liefert z+2^837 s. Alle Starts mit dem Wort sind genau eine Restklasse modulo 2^837.

Im Parameterblock 2^m≤t<2^(m+1) stehen die ersten m Entscheidungen exakt wie faire Bits zur Verfügung. Benutze in der zweiten Hälfte ⌊m/1674⌋ disjunkte vollständige Blöcke von 837 Entscheidungen. Die Wahrscheinlichkeit, dass keiner dieser Blöcke gleich W ist, beträgt (1−2^(−837))^⌊m/1674⌋.

Für einen Präfix der Länge k mit p ungeraden Entscheidungen gilt P(p>3k/5)≤b^k, wobei b=(5/4)/(3/2)^(3/5)<0,981 (Markov für (3/2)^p). Für alle k zwischen ⌈m/2⌉ und m zusammen ist der Ausnahmeanteil höchstens b^⌈m/2⌉/(1−b). Außerhalb dieser beiden Ausnahmen endet W an einem Zeitpunkt mit p≤3k/5. Dort beträgt die Steigung des affinen Ausdrucks höchstens (3^(3/5)/2)^k. Sein konstanter Term ist höchstens (3/2)^k−1, durch Induktion über die verkürzten Schritte. Für m≥64 ist die Steigung kleiner als 1/2, und der konstante Term ist kleiner als X(t)/2, da X(t)≥2^m. Also wird ein kleinerer Parameter erreicht. Die gewöhnliche Uhr beträgt k+p≤8m/5.

Damit hat man für jeden Block m≥64 die explizite Ausnahmeanteilschranke

min(1, b^⌈m/2⌉/(1−b) + (1−2^(−837))^⌊m/1674⌋).

Beide Terme sind O(2^(−δm)) für δ=2^(−848): Für den zweiten nutze 1−u≤exp(−u) und 1674·ln 2<2048. Multiplizieren mit 2^m und Summieren der geometrischen Reihe über die Blöcke bis U gibt die Behauptung, auch bei unvollständigem letzten Block.

## Numerische Zertifikate (Python 3)

```python
from fractions import Fraction as F

M = 3**500
d = 2**382
A = (138*3**240-2**240)//2
B = A*pow(d,-1,M) % M
assert A%2 and 3**203*A+d*2**406<M and 2**405*A<M
a = F(878,1000)
assert a**4 > F(16,27)
upper = (2*a**203/(1-a)
         + 2*sum(F(2,3)**(k//4) for k in range(203,2000))
         + 2*10**60*F(2,3)**500)
assert upper < F(3,10**8)
assert F(5,4)**5 < F(981,1000)**5*F(3,2)**3
assert 3**96 < 2**155  # (3^(3/5)/2)^32 < 1/2

digits = '12211112324114123211122112431142111422111223212211331111211212211232312122112111321141421112211131232211213131211123133112212212311331211213212212141322121111143111222211121123122222113144112121222111132411111122161311121233111322112141211312124211141312121211'
exponents = [144]+[1]*239+list(map(int,digits))
assert len(exponents)==500 and sum(exponents)==837
z = B
for exponent in exponents:
    z, rest = divmod(2**exponent*z-1,3)
    assert rest==0 and z>0 and z%2
```

Die Ausnahmen können einzelne positive Startwerte für alle Zeiten enthalten. Keine der Schranken sichert Konvergenz für sämtliche positiven Zahlen.
