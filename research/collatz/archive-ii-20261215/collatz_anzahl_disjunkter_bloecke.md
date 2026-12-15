# Wie häufig müssen lange Collatz-Blöcke auftreten?

Für die verkürzte Abbildung $T(n)=n/2$ bei geradem und $T(n)=(3n+1)/2$ bei ungeradem $n$ gilt: Für jedes feste positive $a$ mit $3\nmid a$ und alle hinreichend großen $X$ liegen in $[1,X]$ mindestens $X^{0.84}$ paarweise disjunkte Intervalle aus jeweils 56 000 000 000 000 aufeinanderfolgenden ganzen Zahlen, die sämtlich $a$ erreichen. Die Schwelle für $X$ darf von $a$ abhängen.

Insbesondere würde ein einziges Gegenbeispiel zur Collatz-Vermutung dieselbe untere Schranke für Blöcke von Gegenbeispielen erzwingen. Auf seiner Bahn wähle man als $a$ den Wert nach dem ersten ungeraden Eingang. Er ist eine Einheit modulo 3 und erreicht die 1 ebenfalls nicht.

## Von einzelnen Treffern zu disjunkten Intervallen

Schreibe $A=2^{3950}$, $K=56\cdot10^{12}$, $h=19524$ und $p=9826$. Die Blockvorlage am Ende dieser Notiz zeigt, dass jeder Start $A+i$, $1\le i\le K$, nach $h$ Schritten mit $p$ ungeraden Eingängen bei 1 steht. Verschiebt man alle Starts um $2^h b$ mit ganzem $b\ge0$, folgen sie denselben ersten $h$ Paritäten und erreichen nun $1+3^p b$: In jedem Schritt halbiert sich die Differenz und wird bei ungeradem Eingang zusätzlich verdreifacht.

Sei $m\le Y$ ein Start, der $a$ nach $t$ Schritten erreicht. Falls $3\nmid m$, verwende $y=m$. Andernfalls schreibe $m=2^s v$ mit ungeradem $v$ und setze $y=2^s(4v+1)$. Dann ist $3\nmid y$, und $y\le5m$. Außerdem erreicht $y$ den Zielwert $a$ spätestens nach $t+2$ Schritten: Nach $s$ Halbierungen steht die eine Bahn bei $v$, die andere bei $4v+1$. Die zweite durchläuft $4v+1,6v+2,3v+1,(3v+1)/2$; die erste benötigt von $v$ zum selben Endwert nur einen Schritt. Vor diesem Treffen konnte die erste Bahn $a$ nicht erreicht haben, da alle Werte bis einschließlich $v$ Vielfache von 3 sind. Die Abbildung auf diesem zweiten Zweig ist injektiv: Die Zweierbewertung von $y$ liefert $s$, sein ungerader Teil liefert $4v+1$. Beide Zweige zusammen sind höchstens zweifach belegt.

Setze $P=2\cdot3^{p-1}$. Die 2 erzeugt die Einheitengruppe modulo $3^p$, da $v_3(4^{3^j}-1)=j+1$ für $j\ge0$. Es gibt daher genau ein $r\in\{0,\ldots,P-1\}$ mit $2^r y\equiv1\pmod{3^p}$. Für $b=(2^r y-1)/3^p$ erreicht der verschobene Block zunächst $2^r y$ und nach weiteren $r$ Halbierungen den Wert $y$. Damit erreicht jedes seiner Mitglieder $a$ spätestens nach $t+h+P+1$ verkürzten Schritten.

Für ein festes $b$ und festes $r$ ist $y$ eindeutig. Also können höchstens $2P$ Ausgangswerte $m$ denselben Block erzeugen. Unterschiedliche $b$ ergeben disjunkte Blöcke, denn die Verschiebungsschrittweite $2^h$ übersteigt $K$. Der größte Wert jedes Blocks ist höchstens $DY$ für die feste Konstante $D=A+K+5\cdot2^{h+P}$ und $Y\ge1$.

Bezeichne $\pi_a(Y)$ die Zahl der Starts bis $Y$, die $a$ erreichen, und $B_a(X)$ die größte Zahl disjunkter solcher $K$-Blöcke bis $X$. Wir haben bewiesen
$$
B_a(DY)\ge\frac{\pi_a(Y)}{2P},\qquad K B_a(Y)\le\pi_a(Y).
$$
Die erste Schranke bleibt mit Zeitgrenzen gültig: Zählt man rechts nur Treffer bis Zeit $t$, zählen links nur Blöcke, die bis $t+h+P+1$ vollständig treffen. Die Frist setzt eine bekannte Treffzeit des Ausgangswerts voraus. Der Vergleich liefert keine Frist für das erste Treffen einer beliebigen Bahn mit einem kleineren Start.

## Warum der Exponent 0,84 trotz der Konstanten erhalten bleibt

Krasikov und Lagarias beweisen für jedes feste positive $a$ mit $3\nmid a$ den Satz $\pi_a(X)\ge X^{0.84}$ für hinreichend große $X$. Wichtig für die Übertragung ist die im Beweis von Satz 6.1 angegebene Reserve: Satz 2.2 liefert mit $\lambda=1.7922310$ einen Exponenten $\gamma=\log_2\lambda>0.841$, also insbesondere $\pi_a(Y)\gg_a Y^{0.841}$. Nach der Substitution $Y=X/D$ folgt $B_a(X)\gg_a X^{0.841}$ und schließlich $B_a(X)\ge X^{0.84}$ für alle hinreichend großen $X$. Die Abhängigkeit der Konstanten und die sehr große Zeit- und Größenverschiebung erlauben daraus keine numerische Vorhersage für einen konkreten Suchbereich.

Quelle: [Krasikov und Lagarias, Bounds for the 3x+1 Problem using Difference Inequalities, Sätze 2.2 und 6.1](https://arxiv.org/abs/math/0205002).

## Grundlage der Blockvorlage

Leavens und Vermeulen geben in Anhang A3 ihrer vollständigen Tabelle bis $K$ höchstens 1651 gewöhnliche Schritte bis zur 1 an. Sind $t,o$ die verkürzte Zeit und Odd-Zahl eines Offsets $i\le K$, so gilt $t+o\le1651$ und $-266\le t-2o\le45$. Für die obere Schranke multipliziere in jedem Schritt die obere Wachstumsgrenze 2 bei ungeradem und 1/2 bei geradem Eingang. Für die untere verwende $2^t\ge i3^o$ und $3^{12}>2^{19}$, also $o\le639$ und $t-2o\ge -5o/12$.

Nach $3950$ Schritten steht der Offset $i$ im Zyklus $1,2$. Setze $j=3950-(t-2o)$, $u=j\bmod2$ und $q=(j+u)/2$. Der verschobene Start $2^{3950}+i$ hat dieselben ersten Paritäten und steht dann bei $3^q+1+u$, mit $q$ ungeraden Eingängen bis dahin. Der unten geprüfte Restweg für alle benötigten $j$ vervollständigt die Vorlage. Die historische Vollsuche und die lineare Optimierung von Krasikov und Lagarias sind externe Eingaben.

Quelle: [Leavens und Vermeulen, 3x+1 Search Programs, Anhang A3, insbesondere Tabelle 10](https://www.cs.ucf.edu/~leavens/tech-reports/ISU/TR92-01/TR.pdf).

## Rechenkontrolle

```python
def step(x):
    return (3*x+1)//2 if x%2 else x//2

for j in range(3905, 4217):
    q = (j+1)//2
    x = 3**q + 1 + j%2
    odd_count = q
    for _ in range(15574):
        assert x > 1
        odd_count += x%2
        x = step(x)
    assert (x, odd_count) == (1, 9826)

# Kleinere Vorlage 4,5,6 mit h=6, p=2, angewandt auf das Ziel a=5.
# Der Start m=3 führt zu y=13, r=4 und b=23.
for start in (1476, 1477, 1478):
    x = start
    for _ in range(6):
        x = step(x)
    assert x == 208
    for _ in range(7):
        x = step(x)
    assert x == 5
```
