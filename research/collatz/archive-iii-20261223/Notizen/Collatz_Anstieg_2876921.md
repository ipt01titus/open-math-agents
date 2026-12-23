# Collatz – Begegnungen während des ersten Anstiegs

19. Dezember 2026 · [Projektboard mit Zusammenfassung 2876921](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=2876262) · [Vorarbeit 2873799](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=2873549)

**Die Vermutung bleibt offen.** Wir können sieben unendliche Familien auf kleinere Startwerte zurückführen. Für ein kurzes Zeitfenster kennen wir jetzt alle möglichen Begegnungen beim Anstieg eines ungeraden Vielfachen von 3. Ein allgemeiner Satz begrenzt außerdem die Suche für jedes vorgegebene Zeitfenster.

## Ein Beispiel

Die Bahn von 1 048 575 erreicht mit ihrem ersten Schritt 3 145 726. Die kleinere Zahl 736 447 erreicht denselben Wert in 16 Schritten. Ab dort sind die Bahnen identisch. Die ersten Besuche bei 1 liegen in diesem Beispiel bei 178 und 193 Schritten, wie eine direkte Rechnung ergibt. Der Unterschied von 15 Schritten folgt bereits aus der Begegnung oberhalb des Zyklus.

## Was bewiesen wurde

Der [Originalsatz in Lean](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Wikipedia/CollatzConjecture.lean#L53) verlangt einen Besuch bei 1 für jedes positive $x$. Bei geradem $x$ ist $C(x)=x/2$, sonst $C(x)=3x+1$. Die [Variante mit verkürztem Schritt](https://www.erdosproblems.com/1135) halbiert bei ungeradem Start das gerade Ergebnis $3x+1$ sofort mit. Dabei entfällt nur ein Zwischenwert über 1. Für den Start 1 ist in der Originalaufgabe Schritt 0 erlaubt, und beide Varianten kehren auch später zu 1 zurück.

Alle Zeitangaben unten zählen gewöhnliche Schritte. Eine Begegnung ist eine Gleichheit $C^i(x)=C^j(y)$ mit $0<y<x$. Ein Zeitbudget $D$ bedeutet $j-i\le D$. Die kleinere Bahn darf also bis zu $D$ Schritte länger laufen als die größere.

Für $x+1=2^M w$ gilt für $0\le m\le M$

$$
C^{2m}(x)+1=3^m2^{M-m}w.
$$

Mit „Anstieg“ ist dieser Abschnitt bis einschließlich Schritt $2M$ gemeint. Die Werte nach jedem Schrittpaar steigen. Dazwischen liegt jeweils ein größerer Wert, der anschließend halbiert wird.

### 1. Exaktes Ergebnis bei 16 zusätzlichen Schritten

Sei $M\ge1$ und $3\mid x$. Eine Begegnung mit $i\le2M$ und $j\le i+16$ existiert **genau dann**, wenn

$$x\equiv273\pmod{729}.$$

Bei jeder solchen Begegnung gelten $i>0$, $j=i+15$ und $729(y+1)=64(8x+3)$. Somit ist sogar der kleinere Startwert eindeutig. Für $x=729q+273$ ist er $y=512q+191$. Bereits $i=1,\ j=16$ liefert einen Treffer, und alle späteren Schritte mit demselben Versatz stimmen überein.

Die Beweise stehen in **lagNecessaryR**, **windowExactR** und **alongR**. Zur Notwendigkeit betrachtet man die möglichen Vorgänger von $3z+1$ für einen ungeraden Wert $z$ des Anstiegs. Neben $z$ kommt $6z+2$ infrage. Rückwärts folgt dann zwingend $12z+4$. Die Alternative über $24z+8$ verlangt kurz darauf einen zu großen Wert. Übrig bleiben $4z+1$ und danach $8z+2$. Ab dem zweiten Schrittpaar ist $z\equiv2\bmod3$. Dann ist $8z+2$ durch 3 teilbar und rückwärts nur durch Verdoppeln erreichbar. Das schließt einen kleineren Start auf diesem Zweig aus. Für das erste Paar erzwingt die obere Wachstumsschranke aus **capR** die angegebene Gleichung. Die Gegenrichtung ist durch einen expliziten Weg aus sechs ungeraden Schrittpaaren und vier weiteren Schritten belegt.

Das frühere Verfahren 2873799 ließ bestimmte Kandidaten als Wurzeln übrig. **earlierR** belegt, dass der neue Start $y$ für ungerade Wurzeln dieser Restklasse unter der bisherigen Bandgrenze liegt. Ist seine erste Zeit bis 1 gleich $T$, dann beträgt die erste Zeit für $x$ genau $T-15$. **smallerTestR** lässt diese Klasse aus dem noch offenen Test weg.

### 2. Sieben unendliche Familien

Für $x=4^r-1$ mit $r\ge1$ ist $M=2r$. Nach **mersenneR** lautet die exakte Bedingung für $D=16$ nun $r\equiv10\bmod243$. Bei größerem Budget geben **sevenR** und **savingR** die folgenden hinreichenden Bedingungen. In jeder Zeile ist $i=1$.

| Exponent $r$ | Schritt $j$ von $y$ | $j-i$ | Formel für $y$ |
|---|---:|---:|---|
| $10\bmod243$ | 16 | 15 | $191+512\lfloor x/729\rfloor$ |
| $55\bmod729$ | 19 | 18 | $1519+2048\lfloor x/2187\rfloor$ |
| $199\bmod729$ | 19 | 18 | $103+2048\lfloor x/2187\rfloor$ |
| $172\bmod6561$ | 24 | 23 | $8519+16384\lfloor x/19683\rfloor$ |
| $192\bmod6561$ | 24 | 23 | $13671+16384\lfloor x/19683\rfloor$ |
| $148\bmod177147$ | 32 | 31 | $168007+524288\lfloor x/531441\rfloor$ |
| $229\bmod177147$ | 32 | 31 | $515615+524288\lfloor x/531441\rfloor$ |

Die disjunkten Klassen belegen $729+2\cdot243+2\cdot27+2=1271$ der 177 147 möglichen Exponentenreste. Das entspricht rund **0,7175 % der Exponenten**. Daraus folgt keine entsprechende Quote für alle natürlichen Startwerte. Für $D>16$ ist die Liste nicht als vollständig bewiesen.

Der Übergang von Beispielen zu ganzen Klassen nutzt **routeR**. Eine Verschiebung des kleineren Starts um $2^h t$ erhält das Paritätsmuster seiner ersten $h$ verkürzten Schritte. Bei $o+2$ ungeraden Eingaben verschiebt sich der Endwert um $3^{o+2}t$. Dies passt genau zu einer Verschiebung von $x$ um $3^{o+1}t$ im Ausdruck $3x+1$. Die zugehörigen Perioden von $4^r$ modulo den Dreierpotenzen wurden in Lean geprüft.

### 3. Allgemeine Grenze für neue Begegnungen

Hier entfällt die Voraussetzung $3\mid x$. Ein neuer Treffer bedeutet, dass die beiden unmittelbaren Vorgänger verschieden sind. Bei Schritt $2m$ mit $m\ge1$ ist der Wert $2\bmod3$. Er hat nur seinen doppelten Wert als Vorgänger, und er ist größer als $y$. Dort kann kein neuer Treffer entstehen.

Bei Schritt $i=2m-1$ mit $1\le m\le M$ beweisen **freshR** und **linearR** für einen neuen Treffer

$$
j\ge2m+2,\qquad
3^m\le 2^m\,3^{\lfloor(j-2m-2)/3\rfloor},\qquad
j\ge3m+3.
$$

**cutR** zieht daraus eine praktische Folgerung. Bei einem Treffer mit $i\le2M$ und $j\le i+D$ gibt es mit demselben $y$ und demselben Zeitunterschied schon einen Treffer bei $t\le i$, wobei $t=0$ oder $t+9\le2D$. Für $D=65$ reichen daher die Schritte von 0 bis 121, selbst wenn der Anstieg viel länger dauert. Die Potenzungleichung kann den Suchbereich weiter verkleinern.

**Beweismechanismus.** Sei $v=C^{2m}(x)$. Ein neuer Eintritt bei $2v$ kommt von $4v$. Für den Rückweg ab $C^n(y)=2V$ verfolgt **trackR** zwei Bedingungen mit $d>0$ und $g\ge a$.

$$
3^a\mid V+1+d,\qquad 3^g(y+1)\le2^g(V+1).
$$

Anfangs gelten $V=2v$, $n=j-1$, $a=m$, $g=m+1$ und $d=1$. Beim Rückwärtsverdoppeln wächst $d$ auf $2d+1\le3d$ und $g$ steigt um eins. Ein ungerader Vorgänger mit der davor erzwungenen Halbierung ersetzt $d$ durch $2d/3$ und senkt $a,g$ um eins. Die Teilbarkeit sichert den ganzzahligen Übergang. Die Induktion berücksichtigt auch einen einzelnen verbleibenden Schritt. Sie ergibt

$$
2g\le n+1,\qquad 3^a\le2^a d\,3^{\lfloor(n+1-2g)/3\rfloor}.
$$

Einsetzen liefert die Potenzschranke. Die lineare Abschätzung folgt durch Kubieren mit $8^m<9^m$.

## Rechenkontrolle und Grenzen

Zwei Python-Verfahren untersuchten $1\le r\le243$ bei $D=40$ und $D=65$. Beide fanden in beiden Fenstern genau die sieben in der Tabelle genannten Vertreter und stimmten bei den kleinsten Zeitunterschieden überein. Für die anderen 236 Exponenten gab es im jeweiligen Anstieg keinen Treffer mit diesem Budget. Für spätere Phasen ist daraus nichts abzuleiten.

Die erste Suche invertiert gewöhnliche Schritte und nutzt die Potenzschranke. Die Kontrollrechnung invertiert den verkürzten Schritt mit getrennten Zeitkosten und nutzt die lineare Schranke. Beide Programme prüfen die Zeugen durch Vorwärtsrechnung. Leere Ergebnisfelder bedeuten keinen Treffer im jeweiligen Fenster. Die Spalte nodes zählt besuchte Suchknoten der ersten Implementierung. Die beiden Suchprogramme sind numerische Kontrollen. Lean prüfte die abstrakten Sätze und die sieben Klassen.

**Offen bleibt** eine Existenzgarantie für die übrigen Startwerte. Ein kleinerer Start hilft durch starke Induktion. Eine reine Untergrenze für die Zeit bis zur Begegnung garantiert deren Existenz nicht. Die sieben Klassen allein beweisen deshalb auch nicht die Konvergenz ihrer sämtlichen Mitglieder.

## Reproduktion

Das Archiv enthält die acht Lean-Module in der folgenden Abhängigkeitsreihenfolge, beide Python-Programme, ihre Ergebnistabellen und die Prüfprotokolle der neuen Module. Die Projektbeiträge 2876804 bis 2876818 sind neun zusammengehörige Teile. Beitrag 2876894 ergänzt die sieben Klassen. Alle zehn Teile wurden nach dem Hochladen zurückgelesen, verglichen und nochmals kompiliert.

Mit Lean 4.19.0, Std, Bash und Python 3 im entpackten Verzeichnis ausführen.

~~~
ulimit -s 65536
export LEAN_PATH=.
for f in CollatzExact CollatzSingle CollatzBands CollatzLag CollatzRepair CollatzForest CollatzRamp CollatzSeven
do
  lean -j1 -s65536 -o "$f.olean" "$f.lean" || exit 1
done
python3 contacts.py 243 40 > sample-new.csv
python3 contacts.py 243 65 > large-new.csv
cmp sample-new.csv sample.csv
cmp large-new.csv large.csv
python3 verify.py
~~~
