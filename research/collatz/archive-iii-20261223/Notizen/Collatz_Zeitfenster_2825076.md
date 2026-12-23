# Collatz-Bahnen mit einer garantierten Wartezeit und einem späteren Abstieg

**18. Dezember 2026 · [Fünf Lean-Beiträge und Zusammenfassung bei Left to Solve](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=2824732)**

Wir können für dieselben Startwerte zwei Dinge nachweisen. Zunächst treffen sie lange keine kleinere Startbahn. Danach fallen sie innerhalb einer festgelegten Zeit unter den eigenen Startwert. Der Beweis liefert eine Mindestzahl solcher Starts für jeden ausreichend großen Bereich.

## 1. Der verifizierte Satz

Für positive ganze Zahlen sei $C(n)=n/2$ bei geradem $n$ und $C(n)=3n+1$ sonst. Alle Zeitangaben zählen einzelne Anwendungen von $C$. Für $a>1$ setzen wir

$$
\begin{aligned}
G(a)&=\min\{i:\exists\,0<b<a,\ j\ge0,\ C^i(a)=C^j(b)\},\\
F(a)&=\min\{\max(i,j):0<b<a,\ C^i(a)=C^j(b)\},\\
D(a)&=\min\{i:C^i(a)<a\}.
\end{aligned}
$$

Die Zeiten sind nichtnegative ganze Zahlen. Ein leeres Minimum hat Wert unendlich. Ein Abstieg liefert ein Treffen mit $j=0$. Daher gilt $G(a)\le F(a)\le D(a)$.

**Satz fixedWindow.** Für alle ganzen $k\ge2$ und $N\ge23(k+5)$ gibt es mindestens $2^{N-k-4}$ verschiedene Startwerte $1<a<2^N$ mit

$$
\boxed{2k+2\le G(a)\le F(a)\le D(a)\le46(k+5).}
$$

Im Lean-Code stehen unmittelbar der Ausschluss früher Treffen und die Existenz eines Abstiegs. Die Darstellung über die drei Minima ist eine äquivalente Lesart. Die kleinere Bahn darf für die untere Grenze unbegrenzt lange laufen. Die obere Grenze hängt bei festem $k$ nicht von $N$ ab.

| $k$ | Gültig ab $N$ | Frühestes mögliches Treffen | Abstieg spätestens bei Schritt | Mindestanteil bezogen auf $2^N$ |
|---:|---:|---:|---:|---:|
| 2 | 161 | 6 | 322 | 1/64 |
| 5 | 230 | 12 | 460 | 1/512 |
| 10 | 345 | 22 | 690 | 1/16 384 |
| 20 | 575 | 42 | 1 150 | 1/16 777 216 |

Die Zeilen können verschiedene Startmengen betreffen. Für $k=10$ und $N=345$ sind es mindestens $2^{331}$ Starts. Der Beweis gibt keine Liste dieser Starts aus. Die Auswahl der frühesten Darstellung verwendet die gesamte Zukunft kleinerer Bahnen.

## 2. Zwei benachbarte Anstiege

Die [vorige informelle Zählung](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=2821297) ergab mindestens $2^{N-k-26}$ Starts ohne Treffen bis einschließlich $2k+1$, für $k\ge4$ und $N\ge k+26$. Der neue Lean-Satz **many** liefert dafür bereits $2^{N-k-3}$ Starts bei $k\ge2$ und $N\ge k+3$. Im gemeinsamen Bereich wächst die garantierte Mindestzahl um den Faktor $2^{23}=8\,388\,608$. Das ist ein Vergleich der unteren Schranken. Die tatsächliche Zahl kann größer sein.

Wähle $q>0$ so, dass $x=3^kq\equiv3\bmod4$. Nach der Identität

$$
C^{2k}(2^kq-1)=3^kq-1
$$

erreichen die Starts $2^kq-1$ und $2^{k+1}q-1$ die Werte $x-1$ und $z=3x-1$. Vom ersten Wert führt eine Halbierung zu $y=(x-1)/2$. Nun ist $y$ ungerade und $z$ gerade. Beide führen im nächsten Schritt zu $w=z/2$.

Für jeden Wert wählen wir unter allen Darstellungen als $C^t(a)$ den kleinsten positiven Start $a$ und bei gleichem Start die früheste Ankunft $t$. Jedes frühere Paar dieser Bahn ist dann ebenfalls die erste Darstellung seines Werts. Andernfalls könnte man von der besseren Darstellung bis zum Ziel weiterlaufen.

Von den ersten Darstellungen von $y$ und $z$ wählen wir diejenige mit größerem Start, bei Gleichstand die spätere. Am gemeinsamen Nachfolger $w$ verliert sie erstmals die Eigenschaft, erste Darstellung zu sein. Die andere Darstellung führt schließlich ebenfalls zu $w$. Da jede Startbahn diese Eigenschaft höchstens einmal **erstmals** verlieren kann, erzwingen verschiedene $w$ verschiedene ausgewählte Startwerte. Dies schließt Wiederholungen auf derselben Bahn ein.

### Warum beide Ankünfte spät sind

Für $m\ge2$ kann kein positiver Start unter $2^m q$ den Wert $3^m q-1$ vor Schritt $2m$ erreichen. Denn $2(C^2(n)+2)\le3(n+2)$. Ein ungepaarter letzter Schritt zum Ziel muss eine Halbierung sein, weil das Ziel gleich 2 modulo 3 ist. Bei einer früheren Ankunft ergäbe sich

$$
2^{m-1}(3^m q+1)\le3^{m-1}(2^m q+1),
$$

was für $m\ge2,\ q\ge1$ unmöglich ist.

Für $z$ folgt die Mindestzeit $2k+2$. Für $y$ ist der entscheidende Punkt, dass sein kleinster Start höchstens $2^kq-1$ ist. Er liegt unter $y$, denn $3^k\ge2\cdot2^k+1$. Da $y$ ungerade ist, muss der vorherige Wert $2y=x-1$ sein. Die Ankunft bei $y$ benötigt also mindestens $2k+1$ Schritte. Bis einschließlich der gewählten Ankunft ist ein Treffen mit einem kleineren Start ausgeschlossen.

Mit $q_i=4i+4-(3^k\bmod4)$ für $i\ge0$ ergibt sich eine injektive Zuordnung zu Starts $a_i<2^{k+3}(i+1)$. Daraus folgt die behauptete Anzahl für die untere Zeitgrenze.

## 3. Wie viele dieser Starts steigen später ab?

Sei $S(n)=n/2$ bei geradem und $S(n)=(3n+1)/2$ bei ungeradem Eingang. Ein Schritt von $S$ kostet höchstens zwei gewöhnliche Schritte. Für einen geraden Eingang verwenden wir das Gewicht 71 und für einen ungeraden 123. Für $n\ge40$ gilt mit dem jeweiligen Gewicht $w$

$$
\frac{S(n)}{n}\le\left(\frac{w}{100}\right)^2.
$$

Fällt eine Bahn ab $a\ge40$ in $2t$ gewöhnlichen Schritten nie unter $a$, so ist ihr Gewichtsprodukt aus $t$ verkürzten Schritten mindestens $100^t$.

Für verschiedene Startwerte unter $2^N$ beträgt die Summe der Gewichtsprodukte bei $t\le N$ höchstens $194^t2^{N-t}$. Beim Aufteilen nach gerader und ungerader Eingabe bleiben in jedem Zweig die verkürzten Folgezahlen modulo der nächstkleineren Zweierpotenz verschieden. Das folgt im ungeraden Zweig daraus, dass 3 ungerade ist. Daher liefert jede Aufteilung den Faktor $71+123=194$. Die Rechnung setzt keine statistische Unabhängigkeit voraus.

Der Lean-Satz **window** garantiert damit für die Kombination aus frühem Treffverbot und Abstieg bis Schritt $2t$ mindestens

$$
2^{N-k-3}-40-\left\lfloor\frac{194^t2^{N-t}}{100^t}\right\rfloor
$$

Starts für $k\ge2,\ N\ge k+3,\ 0\le t\le N$. Die 40 decken alle kleinen Ausnahmen ab. Negative Untergrenzen geben keine Information. Mit $t=23(k+5)$ und der ganzzahligen Ungleichung $2\cdot194^{23}\le200^{23}$ bleibt mindestens die Hälfte der ursprünglichen Mindestzahl übrig. Das liefert **fixedWindow**.

## 4. Endliche Gegenkontrolle

Für $a=27$ gilt $C^{95}(27)=46=C(15)$ und $C^{96}(27)=23<27$. Die Auswertung aller kleineren Startbahnen bestätigt $G(27)=95$ und $D(27)=96$.

Das folgende Programm geht die Starts in aufsteigender Reihenfolge durch. Sobald eine Bahn einen bereits bekannten Wert erreicht, ist ihr weiterer Verlauf schon in der Menge enthalten. Eine neue Schleife würde den Test abbrechen. Bei einer unbekannten unbeschränkten Bahn wäre die Laufzeit nicht gesichert. Für alle Starts unter $2^{16}$ endete die Berechnung vollständig.

| $k$ | Beobachtete Anzahl mit beiden Eigenschaften unter $2^{16}$ |
|---:|---:|
| 2 | 6 371 |
| 5 | 2 784 |
| 10 | 936 |
| 20 | 284 |
| 50 | 26 |

Diese kleinen Bereiche liegen unter der Mindestgröße von **fixedWindow**. Die Rechnung veranschaulicht die Definitionen und ist vom allgemeinen Beweis unabhängig.

```python
def C(n):
    return n//2 if n%2==0 else 3*n+1

seen = {1,2,4}
counts = {k:0 for k in (2,5,10,20,50)}
samples = {}
for a in range(2,2**16):
    x, fresh, drop, i = a,set(),None,0
    while x not in seen:
        if x<a and drop is None:
            drop=i
        assert x not in fresh
        fresh.add(x)
        x=C(x)
        i+=1
    G=i
    seen.update(fresh)
    while x>=a:
        x=C(x)
        i+=1
    if drop is None:
        drop=i
    for k in counts:
        if G>2*k+1 and drop<=46*(k+5):
            counts[k]+=1
            samples.setdefault(k,(a,G,drop))
print(counts,samples)
```

## 5. Prüfstatus und verbleibende Lücke

**CollatzWindow.lean** enthält die benötigten früheren Lemmata und alle neuen Beweisschritte. Die eigenständige Datei wurde mit Lean 4.19.0 und Std geprüft. Die Axiomlisten von **many**, **window** und **fixedWindow** enthalten ausschließlich propext, Classical.choice und Quot.sound. Die fünf Codebeiträge 2825029, 2825034, 2825035, 2825038 und 2825040 wurden zurückgelesen und mit dem vorherigen Modul erneut kompiliert. Beitrag 2825076 enthält die Zusammenfassung.

Die [Hauptaufgabe](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Wikipedia/CollatzConjecture.lean#L53) verlangt das Erreichen der 1 für alle positiven Starts. Der neue Beweis erzwingt einen Abstieg für eine quantifizierte Teilmenge. Er zeigt weder, dass ein beliebig vorgegebener Start zu dieser Teilmenge gehört, noch, dass sein kleinerer Nachfolger ebenfalls absteigt. Deshalb gab es keinen Lösungs-Pull-Request für die Hauptaufgabe.
