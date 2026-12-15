# Ein Collatz-Block von 56 Billionen aufeinanderfolgenden Startwerten

**Ergebnis.** Für jedes $1\le i\le 56\,000\,000\,000\,000$ erreicht $2^{3950}+i$ die 1 erstmals nach genau 29 350 gewöhnlichen Collatz-Schritten. In der verkürzten Abbildung $T(x)=x/2$ für gerade und $T(x)=(3x+1)/2$ für ungerade $x$ sind das 19 524 Schritte mit 9 826 ungeraden Eingängen.

## Veröffentlichte Eingabe

Leavens und Vermeulen geben für diesen ganzen Bereich die Rekorde der Anzahl gewöhnlicher Schritte bis zum ersten Erreichen der 1 an. Der höchste Wert ist 1 651. Verwendet werden die Vollständigkeitsangabe zu den Tabellen 8–10 und die letzte Zeile von Tabelle 10. Das ist eine Stoppzeitschranke; die bloße Konvergenzverifikation bis zu einer endlichen Grenze würde nicht ausreichen. Diese historische Vollsuche wurde hier nicht wiederholt. [Leavens und Vermeulen, *3x + 1 Search Programs*, Anhang A3](https://www.cs.ucf.edu/~leavens/tech-reports/ISU/TR92-01/TR.pdf)

## Reduktion der 56 Billionen Fälle

Seien $t,p$ die verkürzte Zeit bis zur ersten 1 von $i$ und die Zahl der ungeraden Eingänge bis dahin. Setze $I=t-2p$. Jeder gerade Schritt halbiert den Wert, und jeder ungerade Schritt multipliziert ihn mit einem Faktor zwischen $3/2$ und 2. Durch Multiplikation folgt
$$
i3^p\le 2^t,\qquad 2^{t-2p}\le i.
$$
Insbesondere ist $I\le45$, da $i<2^{46}$. Wegen $3^{12}>2^{19}$ gilt $t\ge19p/12$. Mit $t+p\le1651$ folgt $p\le639$, also $I\ge-5p/12\ge-266.25$. Als ganze Zahl ist $I\ge-266$.

Sei $H=3950$. Bis Schritt $H$ durchlaufen $i$ und $2^H+i$ dieselben Paritäten: Nach $s$ Schritten mit $p_s$ ungeraden Eingängen beträgt ihr Unterschied genau $2^{H-s}3^{p_s}$. Da $t\le1651$, befindet sich die Bahn von $i$ zur Zeit $H$ im Zyklus $1,2$. Für $j=H-I$ gilt daher
$$
u=j\bmod 2,\qquad q=(j+u)/2,\qquad T^H(2^H+i)=3^q+1+u.
$$
Denn nach dem ersten Besuch der 1 liefert jeder volle Umlauf zwei Schritte und einen ungeraden Eingang; bei einem übrig bleibenden Schritt geht 1 auf 2. Somit ist $q$ die Zahl ungerader Eingänge in den ersten $H$ Schritten beider Bahnen. Die verschobene Bahn hat in dieser Zeit die 1 noch nicht erreicht, weil sie in jedem dieser Schritte strikt über der Bahn von $i$ liegt.

Es genügt nun $3905\le j\le4216$. Für alle diese 312 ganzen Zahlen erreicht $3^q+1+u$ die 1 erstmals nach genau 15 574 Schritten. Die Zahl der ungeraden Eingänge auf diesem Restweg ist jeweils $9826-q$. Die unten stehende Rechnung prüft sogar das etwas größere Intervall bis 4235. Es ergeben sich $3950+15574=19524$ verkürzte Schritte und $19524+9826=29350$ gewöhnliche.

## Was aus einem Gegenbeispiel folgen würde

Sei $y$ ein positiver Wert auf einer hypothetischen Gegenbeispielbahn nach ihrem ersten ungeraden Schritt. Er ist teilerfremd zu 3. Weil 2 die Einheitengruppe modulo $3^{9826}$ erzeugt, gibt es beliebig große $r$ mit $2^ry\equiv1\pmod {3^{9826}}$. Setze $b=(2^ry-1)/3^{9826}$. Die Ordnungsbehauptung folgt etwa durch Induktion aus $v_3(4^{3^j}-1)=j+1$.

Verschiebt man den gesamten Block um $2^{19524}b$, bleiben seine ersten 19 524 Paritäten für jeden Start erhalten. Der gemeinsame Endwert 1 steigt um $3^{9826}b$ auf $2^r y$. Nach $r$ weiteren Halbierungen trifft der ganze Block auf $y$. Damit erzwingt jedes Gegenbeispiel beliebig weit oben disjunkte Blöcke von jeweils 56 Billionen aufeinanderfolgenden Gegenbeispielen. Der Schluss gilt für eine nichtperiodische Bahn ebenso wie für einen zusätzlichen Zyklus.

Die Konstruktion liefert keine beliebig wählbare Blocklänge. Um die Schlussrichtung zur Collatz-Vermutung zu vollenden, müsste man zum Beispiel zeigen, dass jedes hinreichend weit oben gelegene Intervall dieser festen Länge einen zur 1 konvergenten Start enthält. Dafür fehlt ein Beweis. Für das Ergebnis über diesen Block wird keine Rekord- oder Prioritätsbehauptung erhoben.

## Reproduzierbare Kontrolle

Python 3 mit beliebig großen Ganzzahlen. Die erste Schleife ist die vollständige zusätzliche Rechnung, die zum veröffentlichten Stoppzeitresultat benötigt wird. Die direkten Proben in der zweiten Schleife kontrollieren die Zusammensetzung.

```python
def first_hit(n, limit):
    odd_count = 0
    for steps in range(limit + 1):
        if n == 1:
            return steps, odd_count
        odd = n % 2
        odd_count += odd
        n = (3*n + 1)//2 if odd else n//2
    raise AssertionError("Zeitgrenze überschritten")

for j in range(3905, 4236):
    u = j % 2
    q = (j + u)//2
    steps, odds = first_hit(3**q + 1 + u, 15574)
    assert (steps, odds + q) == (15574, 9826)

for offset in (1, 2, 27, 35655, 2**45, 51173735510107, 56000000000000):
    assert first_hit(2**3950 + offset, 19524) == (19524, 9826)
```
