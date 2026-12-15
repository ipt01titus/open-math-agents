# Beliebig lange, nachweislich endliche Trefffristen in der Restklasse 27 modulo 4096

Sei C der gewöhnliche Collatz-Schritt und T seine Verkürzung (bei ungeradem x direkt (3x+1)/2). H(n) sei das kleinste max(i,j) mit C^i(n)=C^j(m), 1≤m<n; ohne solches Treffen sei H(n)=∞.

**Satz.** Zu jeder vorgegebenen ganzen Frist h≥21 gibt es eine explizite arithmetische Progression positiver Startwerte n≡27 mod 4096, n≡0 mod 3, für die H(n)>h gilt und die anschließend unter n fallen. Für h=500 gilt auf der konstruierten Progression 501≤H(n)≤644; der erste strikte Abstieg erfolgt genau im gewöhnlichen Schritt 644.

## Konstruktion

Setze q=⌊h/2⌋+1, k=⌈(h−20)/2⌉, und n=27+4096u mit u=3^q v. Die ersten zwölf verkürzten Schritte sind fest, umfassen neun ungerade Entscheidungen und enden nach 21 gewöhnlichen Schritten bei Y=137+19683u. Wähle die kleinste nichtnegative ganze Zahl L mit 2^(k+L)>6·3^k. Wähle v nach der Kongruenz

3^k (138+19683·3^q v) ≡ 2^k modulo 2^(k+L).

Der Koeffizient von v ist ungerade, also beschreibt dies eine volle Restklasse. Man kann v beliebig groß wählen. Aus 2^k | Y+1 folgen k ungerade verkürzte Schritte. Nach s≤k solchen Schritten ist der Wert (3/2)^s(Y+1)−1. Der letzte Wert Z ist durch 2^L teilbar. Wegen Y+1<6n ist Z/2^L<n. Der Abstieg erfolgt spätestens nach 21+2k+L gewöhnlichen Schritten.

**Größe eines Beispiels.** Wählt man den kleinsten nichtnegativen Vertreter v, gilt n<27+4096·3^q·2^(k+L). Wegen der Minimalität von L ist 2^(k+L)≤12·3^k und nach Definition q+k=h−9. Damit ist n<27+49152·3^(h−9)<3^(h+1) für h≥21. Aus H(n)≥h+1 folgt H(n)>log₃ n. So entstehen unendlich viele verschiedene Startwerte mit endlicher Treffzeit oberhalb dieser logarithmischen Schranke: Ihre endlichen Treffzeiten sind unbeschränkt.

## Ausschluss kleinerer Besucher

Angenommen, zwei gewöhnliche Bahnen treffen mit beiden Uhren ≤h zusammen. Liegt der Treffpunkt zwischen einem ungeraden Schritt und seiner erzwungenen Halbierung, gehe auf beiden Bahnen noch einen Schritt. Der Treffpunkt ist danach auf beiden verkürzten Bahnen ein Endpunkt: Die Zwischenzahl ist gerade. Die gewöhnlichen Uhren sind nun ≤h+1. Der Besucher hat höchstens q ungerade Schritte gemacht. Die Ausgangsbahn liegt noch im konstruierten Präfix, da 21+2k≥h+1.

Verfolge den Besucher rückwärts. Die erlaubten verkürzten Rückschritte sind D(x)=2x und O(x)=(2x−1)/3, letzterer genau für x≡2 modulo 3. Jedes Rückwort hat die Form R(x)=a x−b mit a>0 und b≥0. Beide zulässigen Schritte halten einen positiven ganzzahligen Wert positiv.

**Vor dem langen Anstieg.** Sei der Treffpunkt x_i+A_i u, wobei x_i=T^i(27) und i≤12. Für alle diese Punkte gilt 4096 x_i/A_i<29 (siehe Prüfung). Das gleiche Rückwort ist von x_i aus zulässig: Der Unterschied der zwei Werte ist anfangs durch 3^q teilbar und bleibt vor jeder der höchstens q Divisionen durch 3 ein Vielfaches von 3. Setze w=R(x_i). Der tatsächliche Besucher startet bei m=w+a A_i u. Wäre w≥29, so wäre a≥29/x_i und a A_i>4096, also m≥n. Für w≤28 zeigt die endliche Prüfung, dass nur 27 den Punkt x_i erreicht und ihn genau einmal besucht. Damit wird exakt der Hinweg umgekehrt und m=n.

**Im langen Anstieg.** Liegt der Treffpunkt s>0 verkürzte Schritte hinter Y, startet das Rückwort bei (3/2)^s(Y+1)−1. Mit weniger als s Rückschritten bleibt der Wert mindestens Y: Jeder Rückschritt multipliziert die Koordinate x+1 mit mindestens 2/3. Es bleibt der Fall eines Rückworts von mindestens s Schritten. Enthalten seine ersten s Buchstaben d Verdopplungen D, so ist der Wert nach diesen s Schritten

3^d (Y+1)−1−E, wobei 0≤E≤2^d−1.

Denn in der Koordinate x+1 verhält sich O wie die Multiplikation mit 2/3 und D wie Verdopplung minus 1. Der Korrekturterm E beginnt bei null, geht unter O in 2E/3 und unter D in 2E+1 über. Durch Abzug von 3^d·19683u erhalten wir einen positiven ganzzahligen Referenzwert z mit

138·3^d−2^d ≤ z ≤ 138·3^d−1.

Der Unterschied zum tatsächlichen Wert ist durch 3^q teilbar; daher ist der restliche Rückweg auch vom Referenzwert z aus zulässig. Schreibe diesen Restweg als R(x)=a x−b und setze w=R(z). Dann ist m=w+a·3^d·19683u. Für w≥29 folgt a≥29/z und daher a·3^d·19683>4096, denn 29·19683>4096·138. Also bleibt nur w≤28.

Alle verkürzten Bahnen der Zahlen 1 bis 28 sind bis zur 1 höchstens 4616, und danach im Zyklus 1,2. Für d≥4 liegt das gesamte z-Intervall oberhalb von 4616. Für d=1,2,3 trifft keine dieser Bahnen eines der Intervalle [412,413], [1238,1241], [3718,3725]. Für d=0 bleibt z=137; nur die 27 erreicht ihn, und zwar genau einmal. Alle s Rückschritte waren dann O, und der weitere Rückweg muss die zwölf ursprünglichen Schritte zurückverfolgen. Wieder ist m=n. Das schließt jedes behauptete Treffen mit einem kleineren Start aus.

## Der Fall h=500

Hier sind q=251, k=240 und L=143. In den ersten 21 gewöhnlichen Schritten liegt kein Wert unter n (Präfixprüfung unten), danach folgen 240 wachsende ungerade Schrittpaare. Für ihren Endwert gilt 2^142 n≤Z<2^143 n: Die obere Schranke folgt aus Y+1<6n, die untere aus Y+1>4n und 4·3^240 ≥ (2^142+1)2^240. Folglich unterschreitet erst die 143. anschließende Halbierung den Startwert. Das ergibt 21+480+143=644. Ein strikter Abstieg ist ein Treffen mit einer kleineren Bahn bei Besucheruhr null.

## Prüfung und Beispiel mit Python 3

```python
def T(x):
    return (3*x+1)//2 if x%2 else x//2

def C(x):
    return 3*x+1 if x%2 else x//2

paths = {}
for w in range(1, 29):
    path = [w]
    while path[-1] != 1:
        assert len(path) <= 150
        path.append(T(path[-1]))
    paths[w] = path

x, A = 27, 4096
for i in range(13):
    assert x >= 27 and A >= 4096 and 4096*x < 29*A
    assert paths[27].count(x) == 1
    assert all(x not in path for w,path in paths.items() if w != 27)
    if i == 12:
        break
    assert A % 2 == 0
    A = A*(3 if x%2 else 1)//2
    x = T(x)
assert (x,A) == (137,19683)
values = set().union(*paths.values())
assert max(values) == 4616
for d in (1,2,3):
    assert not any(138*3**d-2**d <= z < 138*3**d for z in values)
assert 138*3**4-2**4 > max(values)
q,k,L = 251,240,143
assert 4*3**k >= (2**142+1)*2**k and 6*3**k < 2**(k+L)
mod = 2**(k+L)
v = (2**k-3**k*138)*pow(3**k*19683*3**q, -1, mod) % mod
n = 27+4096*3**q*v
x = n
for i in range(1,645):
    x = C(x)
    assert (x < n) == (i == 644)
print(n)
```

Der Satz begrenzt die benötigte Zeit in den konstruierten Progressionen. Für beliebige positive Startwerte fehlt eine allgemeine obere Schranke.
