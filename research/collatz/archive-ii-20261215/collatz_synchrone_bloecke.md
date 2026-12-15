# Viele disjunkte Blöcke mit derselben Treffzeit

Ergänzung vom 15. Dezember 2026. Diese Rechnung verbindet die [synchrone Verschiebung](collatz_bloecke_von_35654.md) mit einem gleichmäßigen unteren Wert für die Zahl von Rückwegen. Sie verwendet keine Dichteannahme über Vorfahren eines festen Ziels.

Sei $T$ der verkürzte Collatz-Schritt, und sei $p_k(n)$ die Zahl ungerader Eingänge in den ersten $k$ Schritten. Gegeben sei eine Vorlage aus $K$ aufeinanderfolgenden positiven Zahlen $a$, alle mit $T^h(a)=1$ und $p_h(a)=p$. Ihr größtes Element sei $A$. Die Vorlage mit $K=35\,654$ ist im Archiv vollständig nachgerechnet. Die [größere Vorlage](collatz_block_56_billionen.md) setzt eine veröffentlichte endliche Suche voraus.

**Behauptung.** Fixiere $n\ge1$ und $d\ge1$. Für jedes hinreichend große $X$ gibt es mindestens $X^{11/40}$ paarweise disjunkte verschobene Kopien der Vorlage in $[1,X]$ und eine gemeinsame Zeit $k=O(\log X)$, so dass für jedes Element $m$ dieser Kopien gilt
$$
T^k(m)=T^k(n),\qquad p_k(m)\equiv p_k(n)\pmod d.
$$
Alle verschobenen Starts haben untereinander sogar exakt dieselbe Anzahl ungerader Eingänge. Die Schwelle für $X$ hängt von Vorlage, $n$ und $d$ ab.

## Rückwärtsverzweigung

Eine positive Zahl $y$ mit $3\nmid y$ nennen wir Einheit. Die beiden inversen Schritte sind $D(y)=2y$ und $O(y)=(2y-1)/3$. Letzterer ist als Schritt zwischen Einheiten genau bei $y\equiv2\pmod3$ und $y\not\equiv5\pmod9$ zulässig. Dann ist das Ergebnis positiv und ungerade.

Sei $F_{e,j}(y)$ die Anzahl der Wörter mit genau $e$ Schritten $D$ und $j$ Schritten $O$, die bei $y$ rückwärts durch Einheiten führen. Für $j=0$ gibt es genau ein Wort. Sonst zerlegt man nach dem ersten Schritt. Für $e>0$ trägt $D$ den Wert $F_{e-1,j}(2y)$ bei. Bei zulässigem $O$ kommt $F_{e,j-1}((2y-1)/3)$ hinzu. Das ergibt eine vollständige Rekursion. Modulo $3^{j+1}$ sind beide Tests und die benötigten Reste nach dem Schritt bestimmt. Die Rechnung unten ergibt
$$
\min_{3\nmid y}F_{34,11}(y)=29\,080.
$$
Verschiedene Wörter gleicher Länge liefern verschiedene Vorfahren, weil die Vorwärtsbahn jedes Vorfahren ihr Paritätswort eindeutig festlegt.

## Gleiche Zeit und gleiche Verschiebungsform

Setze $P=2\cdot3^p$, $C=h+P+4(d-1)$ und $k=C+45r$ mit $r\ge0$. Für hinreichend große $r$ ist $y=T^k(n)$ eine Einheit, denn irgendwann gibt es einen ungeraden Eingang, und anschließend bleibt die Bahn teilerfremd zu 3. Wende $r$ der obigen 45-Schritt-Blöcke rückwärts an. Es entstehen mindestens $29080^r$ verschiedene Werte.

Wähle $0\le c<d$ so, dass $p+11r+c+1\equiv p_k(n)\pmod d$. Füge bei jedem Wert genau $c$ Rückwege der Länge 4 mit je einem $O$ ein. Dazu wählt man $1\le s\le4$ mit $2^s y'\equiv1\pmod3$ und $2^s y'\not\equiv1\pmod9$ für den jeweils aktuellen Wert $y'$. Die beiden Exponenten passender Parität unterscheiden sich um 2 und können nicht beide den Rest 1 modulo 9 liefern. Man führt $s-1$ Verdopplungen, ein $O$ und noch $4-s$ Verdopplungen aus. Der Endwert $v$ bleibt eine Einheit.

Es bleiben $L=k-h-45r-4c\ge P$ Schritte. Da 2 modulo $3^{p+1}$ die Ordnung $P$ hat, existiert $0\le b<P$ mit
$$
2^b\equiv 2^L v-3\pmod{3^{p+1}}.
$$
Die Ordnung folgt durch Kubieren aus $v_3(4^{3^i}-1)=i+1$. Nun ist $z=(2^L v-2^b)/3$ positiv, ganz und kongruent zu 1 modulo $3^p$. Von $z$ aus führen $b$ Halbierungen, ein ungerader Schritt und $L-b-1$ Halbierungen zu $v$. Verschiebe die Vorlage um $2^h(z-1)/3^p$. Die ersten $h$ Paritäten jedes Elements bleiben erhalten und sein Endwert ist $z$. Damit stimmen Zeit und geforderte Kongruenz.

Verschiedene Werte nach den ersten $45r$ Rückschritten bleiben durch die gleich langen Ergänzungen verschieden, da man sie vorwärts wiedergewinnt. Die Verschiebungen sind verschiedene Vielfache von $2^h$. Für die beiden genannten Vorlagen ist $K\le2^h$. Dies gilt auch allgemein, da zwei verschiedene Elemente mit gleichem Rest modulo $2^h$ verschiedene Endwerte haben. Die Blöcke sind also disjunkt.

## Größenabschätzung

Jeder Rückschritt hat höchstens den Faktor 2, bei $O$ höchstens $2/3$. Zudem gilt $T^k(n)+1\le(3/2)^k(n+1)$. Somit ist jedes verschobene Element höchstens
$$
 A+2^h z/3^p\le A+2^k y/3^{p+11r+c+1}\le (A+3^C(n+1))3^{34r}.
$$
Für gegebenes $X$ wähle das größte $r$, für das die rechte Seite höchstens $X$ ist. Damit ist die Anzahl mindestens eine feste positive Konstante mal $X^{\log_3(29080)/34}$. Wegen $29080^{40}>3^{374}$ absorbiert der Überschuss über $11/40$ die Konstante für hinreichend großes $X$.

**Grenze des Arguments.** Würde $n$ die 1 verfehlen, träfe das auch auf alle diese Blöcke zu. Ihre Anzahl wächst, doch der Beweis liefert keinen Start $m<n$. Eine Aussage für jedes einzelne $n$ bleibt erforderlich. Die [Schranke mit Exponent 0,84](collatz_anzahl_disjunkter_bloecke.md) betrifft ein festes Ziel ohne die gemeinsame Zeitbedingung.

## Endliche Kontrolle

Die Tabelle ist nach der Anzahl erlaubter Verdopplungen aufgebaut. Bei festem $e$ ist die Zeile für $j-1$ bereits aktualisiert. Der alte Wert für $j$ steht für $e-1$. Vor der ersten Runde ist der Beitrag einer Verdopplung null. Alle Einträge sind höchstens $2^{45}$, da die Wörter höchstens 45 Bits haben.

```python
import numpy as np

M = [3**(j+1) for j in range(12)]
Y = [np.arange(m, dtype=np.int64) for m in M]
f = [np.zeros(m, dtype=np.int64) for m in M]
double = [(2*y) % m for y,m in zip(Y,M)]
odd = [((2*y-1)//3) % (m//3) for y,m in zip(Y,M)]
legal = [(y%3 == 2) & (y%9 != 5) for y in Y]
for e in range(35):
    f[0][:] = 1
    for j in range(1,12):
        f[j] = f[j][double[j]] + legal[j]*f[j-1][odd[j]]
assert min(f[11][1::3].min(), f[11][2::3].min()) == 29080
assert 29080**40 > 3**374
for y in range(1,10):
    if y%3:
        assert any((2**s*y)%9 in (4,7) for s in range(1,5))
```
