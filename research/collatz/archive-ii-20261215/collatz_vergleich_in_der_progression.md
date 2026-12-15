# Treffen zweier Bahnen aus der Progression 1 modulo einer Dreierpotenz

Seien $P\ge4$, $M=3^P$ und $T(x)=x/2$ für gerade bzw. $(3x+1)/2$ für ungerade positive ganze Zahlen. Nehmen wir an, die Starts $1+MB$ und $1+MC$ treffen sich nach $i$ bzw. $j$ verkürzten Schritten, wobei $0\le i,j\le P$. Bezeichne mit $u,v$ die jeweiligen Zahlen ungerader Eingänge bis zum Treffpunkt.

**Satz.** Für positive Parameter gilt die exakte Beziehung
$$C/B=2^{j-i}3^{u-v}.$$
Insbesondere stimmen $B$ und $C$ nach Entfernung aller Faktoren 2 und 3 überein. Für nichtnegative Parameter kann der Parameter 0 innerhalb dieser Frist ausschließlich Bahnen mit Parameter 0 treffen.

### Beweis

Für ein tatsächlich durchlaufenes Wort $w$ der Länge $i$ mit $u$ ungeraden Schritten schreibe die affine Endwertfunktion als
$$T_w(x)=(3^u x+c_w)/2^i.$$
Bei der Auswertung $T_w(1)$ werden die Schritte des Wortes als affine Operationen beibehalten, auch wenn sie an dieser Stelle nicht der Parität entsprechen. Setze $V_w=2^P T_w(1)$, eine positive ganze Zahl. Beim realen Start $1+MB$ lautet der mit $2^P$ multiplizierte Endwert
$$V_w+M\,2^{P-i}3^u B.$$
Sind zwei reale Endwerte gleich, sind die beiden $V$ kongruent modulo $M$. Wir zeigen, dass sie dann gleich sind.

Mit $r=3/2$ ist der Wert an 1 bei $i$ Schritten höchstens $2r^i-1$, dem Wert von $i$ aufeinanderfolgenden ungeraden Schritten. Insbesondere liegen alle $V$ strikt zwischen 0 und $2M$. Verschiedene kongruente Werte hätten also Differenz genau $M$. Im Ausdruck für die realen Endwerte folgt daraus, dass mindestens eines der beiden Wörter keinen ungeraden Schritt hat: Andernfalls wäre die Differenz durch $3M$ teilbar. Für das Wort ohne ungeraden Schritt ist $V$ eine Zweierpotenz $2^{P-j}$ und damit kleiner als $M$.

Das Wort mit dem größeren Wert müsste $V>M$ erfüllen. Enthält es einen geraden Schritt, ist sein Wert an 1 höchstens $r^i-1$. Für diese Abschätzung ersetze alle bis auf einen geraden Schritt durch ungerade Schritte; das vergrößert den Wert. Die verbleibende Halbierung liefert den größten Endwert, wenn sie ganz am Anfang steht, da eine Halbierung vor einem ungeraden Schritt einen um $1/4$ größeren Wert ergibt als die umgekehrte Reihenfolge. Folglich wäre $V<2^Pr^i\le M$.

Es bleibt ein rein ungerades Wort. Für $i\le P-2$ ergibt es $V<2^{P+1}r^{P-2}=(8/9)M$. Für $i=P$ bzw. $i=P-1$ müsste der kleinere Wert $V-M$ daher $3^P-2^P$ bzw. $3^{P-1}-2^P$ sein. Beide Zahlen sind für $P\ge4$ ungerade und größer als 1. Keine kann die erforderliche Zweierpotenz sein. Also sind die virtuellen Werte gleich. Nach Kürzen der übrigen Terme folgt die Behauptung.

### Konsequenzen für P = 9826

* Ist $B$ teilerfremd zu 6, erzwingt die Ganzzahligkeit von $C$ nichtnegative Exponenten in der Formel für $C/B$. Es gibt also keinen kleineren Vergleichsstart in der Progression mit beiden Treffzeiten höchstens 9826. Solche $B$ haben natürliche Dichte $1/3$.
* Sind die Treffzeiten gleich, entfällt der Zweierfaktor. Schon $3\nmid B$ schließt dann jeden kleineren Parameter aus. Das betrifft zwei Drittel aller Parameter.
* Ein Beispiel mit ungeradem Start: Sei $B=2b$, wobei $b$ ungerade und teilerfremd zu 3 ist und $Mb\equiv-1\pmod{2^P}$ gilt. Solche $b$ gibt es nach dem chinesischen Restsatz unendlich oft. Der einzige mögliche positive kleinere Parameter ist $C=b$. Sein Start $1+Mb$ macht zunächst $P$ Halbierungen, während der größere Start $1+2Mb\equiv-1\pmod {2^{P+1}}$ während der ersten $P$ Schritte ansteigt. Auch dieser Vergleich scheidet aus.
* Die Gleichheit des von 2 und 3 freien Anteils bleibt bei einer Kette solcher Treffen erhalten, sofern jeder verwendete Start in der Progression liegt und für jedes Treffen beide Schrittzahlen höchstens $P$ betragen.

Die Aussagen betreffen Treffen innerhalb derselben Progression. Ein gerader Start fällt schon mit seiner ersten Halbierung unter den Startwert. Der Satz liefert weder eine allgemeine Abstiegsfrist noch einen Ausschluss späterer Treffen.

### Endlicher Kontrollversuch

Der Beweis gilt für alle $P\ge4$. Der folgende ergänzende Test gruppiert die tatsächlich erreichten Endwerte für kleine Moduln.

```python
def core(b):
    if b:
        for prime in (2, 3):
            while b % prime == 0:
                b //= prime
    return b

for p in range(4, 16):
    seen = {}
    for b in range(701):
        x = 1 + 3**p*b
        label = core(b)
        for _ in range(p+1):
            assert seen.setdefault(x, label) == label
            x = (3*x+1)//2 if x%2 else x//2
```
