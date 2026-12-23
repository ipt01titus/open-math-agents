# Collatz · Erstes Treffen und erster Abstieg

**18. Dezember 2026** · [Projektbeiträge ab Nr. 2827841](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=2827600) · [Aufgabe](https://lefttosolve.com/p/CollatzConjecture.collatz_conjecture)

Die Collatz-Vermutung bleibt offen. Der neue Beweis gibt für viele Startwerte an, wann sie erstmals eine kleinere Startbahn treffen und wie lange es danach mindestens noch bis zum Abstieg dauert. Ein zweiter Satz gibt eine berechenbare Abstiegsfrist für ganze Restklassen.

## Was Lean bestätigt

Wir zählen jeden Schritt der gewöhnlichen Abbildung $C$ einzeln. Für gerades $n$ ist $C(n)=n/2$, sonst $C(n)=3n+1$. Für $a>1$ seien

$$
G(a)=\min\{i\ge0:\exists b,j\in\mathbb N,\ 0<b<a,\ C^i(a)=C^j(b)\},\qquad
D(a)=\min\{i\ge0:C^i(a)<a\}.
$$

Ein leeres Minimum hat Wert unendlich. Die Zeit $j$ auf der kleineren Bahn ist unbeschränkt. Ein Abstieg liefert ein Treffen mit $j=0$. Daher gilt immer $G\le D$.

**Satz jointWindow.** Zu allen ganzen $k\ge2$ und $N\ge20(k+5)$ gibt es mindestens $2^{N-k-4}$ verschiedene Startwerte $1<a<2^N$, für die gleichzeitig gilt

$$
2k+2\le G<D<\frac{261}{8}(k+5),\qquad
2^{k+2} C^G(a)\ge 3^{k+1}a,\qquad
3^{k+1}<2^{k+2+D-G}.
$$

Das letzte Resultat gibt eine Mindestwartezeit nach dem ersten Treffen. Für $k=10$ etwa ist $2^{17}<3^{11}$, daher genügen fünf weitere Schritte nicht.

| $k$ | $N$ | Mindestzahl der Starts | $G$ mindestens | $D$ höchstens | $D-G$ mindestens |
|---:|---:|---:|---:|---:|---:|
| 2 | 140 | $2^{134}$ | 6 | 228 | 1 |
| 10 | 300 | $2^{286}$ | 22 | 489 | 6 |
| 20 | 500 | $2^{476}$ | 42 | 815 | 12 |

Der [Vorgängersatz fixedWindow](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=2824732) brauchte $N\ge23(k+5)$ und garantierte bei gleicher Mindestzahl $D\le46(k+5)$. Der Faktor der oberen Schranke sinkt um rund 29,1 Prozent. Das vergleicht zwei Garantien. Die ausgewählten Startwerte können sich unterscheiden.

## Wie der Beweis die Zeitpunkte trennt

1. Aus der bisherigen Konstruktion nehmen wir $q=4i+4-(3^k\bmod 4)$ für $i\ge0$. Mit $x=3^kq$ führen die beiden Vorgänger $(x-1)/2$ und $3x-1$ zum selben Wert $w=(3x-1)/2$. Jedem $q$ ordnet der Beweis einen verschiedenen Start $1<a<2^{k+1}q$ zu. Bei $w$ verliert die Bahn erstmals ihre minimale Darstellung, geordnet zuerst nach Startwert und dann nach Zeit. Dieser Zeitpunkt liegt bei mindestens $2k+2$.
2. Sobald die Bahn später unter $a$ fällt, kann dieser Verlust keine Wiederholung auf derselben Bahn sein. Man könnte die Schleife auslassen und erhielte einen früheren Abstieg. Also trifft die Bahn dort erstmals eine kleinere Startbahn. Die Ungleichung $a+1\le2^{k+1}q$ liefert die angegebene untere Schranke für $w$. Da nach jedem Schritt mindestens die Hälfte des vorherigen Werts übrig bleibt, gilt $w\le 2^{D-G}C^D(a)<2^{D-G}a$. Das ergibt den Abstand.
3. Um den späteren Abstieg zu garantieren, entfernen wir aus der Menge von $2^{N-k-3}$ Kandidaten alle unter 40 000 und alle, für die keine rechtzeitige Abnahme nachgewiesen wird. Der folgende Gewichtstest mit $z=k+5$ begrenzt die zweite Anzahl auf $2^{N-k-5}$. Damit bleiben mindestens $2^{N-k-4}$ Kandidaten übrig.

## Eine Frist aus den unteren Binärstellen

Für $n\ge40\,000$ und $z\ge1$ setzen wir $t=20z$. Wir starten bei $n\bmod 2^t$ und führen $t$ verkürzte Schritte aus. Der folgende Python-Code verwendet ausschließlich ganze Zahlen.

```python
def frist(n, z):
    if n < 40000 or z < 1:
        return None
    t = 20 * z
    x = n % (1 << t)
    produkt = 1
    for _ in range(t):
        if x % 2:
            produkt *= 122475
            x = (3*x + 1) // 2
        else:
            produkt *= 70711
            x //= 2
    if produkt < 100000**t:
        return (261*z - 1) // 8
    return None
```

**Sätze deadline und sparse.** Eine ausgegebene Zahl garantiert einen Abstieg spätestens nach so vielen gewöhnlichen Schritten. Für höchstens $2^{19z}$ der $2^{20z}$ Restklassen gibt der Test keine Frist aus. Das gilt unabhängig von der Größe des Startwerts oberhalb der Schwelle. Ein erfolgloser Test lässt die Frage offen.

- Zahlen mit denselben unteren $t$ Bits haben in den ersten $t$ verkürzten Schritten dieselben Paritäten. Jeder Schritt verbraucht eine Stelle der bekannten Zweierpotenz im Modul.
- Bei $e$ geraden und $o$ ungeraden Eingaben beträgt die gewöhnliche Zeit $e+2o$. Ist sie mindestens $261z/8$, so gilt $8o\ge101z$. Wegen $70711^{59}122475^{101}\ge100000^{160}$ kann das Produkt dann nicht unter der Testschwelle liegen.
- Bei kürzerer Dauer und ausbleibendem Abstieg bleibt der Wert immer mindestens 40 000. Für jeden verkürzten Schritt ist das Verhältnis von neuem zu altem Wert höchstens das Quadrat des zugehörigen Gewichts geteilt durch $100000^2$. Multiplikation zeigt erneut, dass die Testschwelle erreicht wird.
- Die Summe der Produkte über alle Klassen beträgt höchstens $193186^t$. Das folgt durch Aufteilung nach Parität. Aus $2\cdot193186^{20}\le200000^{20}$ folgt die angegebene Anzahl möglicher Ausnahmen.

**Kontrollrechnungen.** Bei $z=1$ ergibt eine separate vollständige Auszählung 910 596 erfolgreiche Klassen von 1 048 576, also etwa 86,84 Prozent mit einer Frist von 32 Schritten. Die übrigen 137 980 entsprechen den Paritätsfolgen mit mindestens 13 ungeraden Eingaben. Die genaue Auszählung ist eine Zusatzrechnung außerhalb von Lean. Der allgemeine Beweis der oberen Schranke steht in Lean.

Für $n=1\,048\,575$ bleiben $z=1$ und $z=2$ erfolglos. Bei $z=3$ liefert der Test 97. Lean prüft in `missed` zusätzlich $C^{88}(n)=970\,741<n$. Damit ist weder eine Minimalität von 88 vorausgesetzt noch für den Test erforderlich.

## Wo der allgemeine Beweis fehlt

Ein kleinstes Gegenbeispiel ab 40 000 müsste bei jedem $z$ durch den Test fallen. Der Anteil der unentschiedenen Klassen geht gegen null. Daraus folgt nicht, dass eine feste positive Zahl unmöglich in allen diesen Mengen liegen kann. Auf jeder einzelnen Stufe liefert $2^{20z}-1$ sogar eine Folge ausschließlich ungerader Eingaben für die ersten $20z$ verkürzten Schritte. Der Startwert wechselt dabei mit $z$. Weder eine allgemeine Frist für jedes $n>1$ noch ein Gegenbeispiel ist damit gewonnen.

## Prüfung und Veröffentlichung

Die eigenständig kompilierbare Datei `CollatzJoint.lean` verwendet Lean 4.19.0 und `import Std`. Der neue Abschnitt beginnt nach `fixedWindow` im Namensraum `CollatzAncestor.Short`. Prüfung mit `lean CollatzJoint.lean`. Die Axiomabfrage ergibt nur eine Teilmenge von `propext`, `Classical.choice` und `Quot.sound`.

Die sechs Codebeiträge 2827841, 2827846, 2827853, 2827855, 2827857 und 2827859 wurden vom Projektboard zurückgelesen, mit dem eingereichten Text verglichen und zusammen mit dem Vorgänger erneut kompiliert. Beitrag 2827882 hält Ergebnis und Lücke fest. Es handelt sich um Teilresultate im Projekt. Für die vollständige Zielaussage wurde kein Pull Request eingereicht.

SHA-256 der Lean-Datei  
`3c37e264e8ec7ad1ca2675512cfdec13ee9f73ef8ed676d4f8b64d327fe01984`
