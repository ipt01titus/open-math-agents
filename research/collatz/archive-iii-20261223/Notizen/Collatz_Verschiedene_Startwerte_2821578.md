# Unendlich viele verschiedene Collatz-Startwerte mit langen Wartezeiten

**18. Dezember 2026 · [Lean-Code und Zusammenfassung bei Left to Solve](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=2821297)**

Die [bisherige Konstruktion](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=2817916) ließ offen, ob ein einziger Start für beliebig viele Fristen als Zeuge dienen könnte. Diese Lücke ist geschlossen. Der neue Beweis verwendet zwei Bahnen, die verschiedene hohe Werte erreichen und im nächsten Schritt zusammenlaufen. Jeder solche Treffpunkt lässt sich einem anderen Start zuordnen.

Die [Collatz-Vermutung](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Wikipedia/CollatzConjecture.lean#L53) bleibt offen. Der Satz gibt eine untere Grenze für die Wartezeit. Er garantiert kein späteres Treffen.

## 1. Ergebnis

Für positive ganze Zahlen sei $C(n)=n/2$ bei geradem $n$ und $C(n)=3n+1$ sonst. Schreibe

$$
G(a)=\min\{i\ge0:\exists\,0<m<a,\ j\ge0,\ C^i(a)=C^j(m)\}.
$$

Ist die Menge leer, setzen wir $G(a)=\infty$. Die kleinere Bahn darf beliebig lange laufen. Würde die größere unter ihren Startwert fallen, wäre dies bereits ein Treffen mit $j=0$.

**In Lean geprüfte Aussage.** Es gibt Folgen $K_h,a_h$ für ganze $h\ge0$ mit paarweise verschiedenen $a_h$ und

$$
2^{h+22}\le K_h<2^{h+23},\qquad 1<a_h<2^{K_h},\qquad
G(a_h)>2K_h+2h+2.
$$

**Folgerung.** Für unendlich viele verschiedene $a$ gilt

$$
\boxed{G(a)>2\log_2 a+2\log_2(\log_2 a)-44.}
$$

Denn $\log_2 a_h<K_h$ und $\log_2(\log_2 a_h)<h+23$. Insbesondere scheitert jede Frist $2\log_2 a+c$ mit festem $c$ bei unendlich vielen Starts. Die Aussage gilt auch, wenn beide Bahnen die Frist einhalten müssten. Sie macht keine Aussage über den Anteil dieser Starts an allen natürlichen Zahlen.

## 2. Der Zählschritt

Betrachte alle Darstellungen eines Werts $v$ als $C^t(a)$. Wähle zuerst den kleinsten positiven Start $a$, dann die früheste Ankunftszeit $t$ dieses Starts. Dieses Paar heißt hier die erste Darstellung.

Ist $(a,t)$ die erste Darstellung, so gilt das auch für jeden früheren Punkt dieser Bahn zum jeweiligen Zeitpunkt. Denn von einer besseren Darstellung eines früheren Punkts aus könnte man die restlichen Schritte ausführen und erhielte auch für $v$ eine bessere Darstellung. Dasselbe Argument erfasst einen früheren Besuch durch denselben Start.

Nun seien $b\ne z$ und $C(b)=C(z)=w$. Betrachte die ersten Darstellungen von $b$ und $z$. Wähle das Paar mit dem größeren Start, bei Gleichstand das mit der späteren Ankunft. Sein nächster Schritt nach $w$ kann keine erste Darstellung mehr sein. Schließlich führt auch das andere Paar in einem Schritt nach $w$ und behält seinen Vorrang.

Damit ist $w$ auf der ausgewählten Bahn **der erste Wert, dessen Darstellung nicht mehr die erste ist**. Das passiert auf einer gegebenen Startbahn genau einmal, falls es überhaupt passiert. Verschiedene $w$ erzwingen daher verschiedene ausgewählte Starts. Dieses Argument setzt weder die Vermutung noch den Ausschluss anderer Zyklen voraus.

## 3. Zwei hohe Vorgänger desselben Werts

Setze $s=h+15$. Wir suchen

$$
3^K+95=2^{s+7}q,\qquad x=3^s q\equiv3\pmod4.
$$

Dazu wähle $r=3^s\bmod4$ und fordere, dass $3^K+95+2^{s+7}r$ durch $2^{s+9}$ teilbar ist. Dann gilt $q\equiv-r\bmod4$, also $x\equiv-1\bmod4$. Die Kongruenz für $K$ ist in jedem Intervall aus $2^{s+7}$ aufeinanderfolgenden Exponenten lösbar. Modulo 8 genügt ein gerader Exponent. Die Identität $3^{2^{i+1}}=1+2^{i+3}u_i$ mit ungeradem $u_i$ folgt durch Quadrieren, beginnend mit $u_0=1$. Darum lässt sich jedes weitere Bit durch Beibehalten des Exponenten oder Erhöhen um $2^{i+1}$ einstellen. Wir beginnen das Suchintervall bei $2^{h+22}$.

Für den Aufstieg gilt $C^{2d}(2^d u-1)=3^d u-1$ bei positivem $u$. In der folgenden Tabelle bedeutet E eine Halbierung und O den ungeraden Schritt samt anschließender Halbierung.

| Start | Nach erstem Anstieg | Folge | Danach | Letzter Abschnitt |
|---|---|---|---|---|
| $2^{K-2}-1$ | $3^{K-2}-1$ | EEEOOE | $2^{s+1}q-1$ | $s+1$ Paare bis $z=3x-1$ |
| $2^K-1$ | $3^K-1$ | EEEEEOEE | $2^{s-1}3q-1$ | $s-1$ Paare bis $x-1$, dann Halbierung bis $b=(x-1)/2$ |

Weil $x\equiv3\bmod4$, ist $b$ ungerade und $z$ gerade. Beide führen zu

$$
w=(3x-1)/2,\qquad 2^{h+22}(2w+1)=3^{h+16}(3^K+95).
$$

Mit wachsendem $h$ wächst auch $K$ strikt. Nach Division durch $2^{h+22}$ sieht man, dass $w$ ebenfalls strikt wächst. Abschnitt 2 liefert die verschiedenen Starts, jeweils unter $2^K$.

## 4. Weshalb die erste Ankunft spät sein muss

Es gilt $2(C^2(n)+2)\le3(n+2)$. Bei einer ungeraden Schrittzahl kann der letzte Schritt zu $b$ oder $z$ nur eine Halbierung sein. Ein ungerader Eingang ergäbe nämlich einen geraden Wert, der 1 modulo 3 ist. Dagegen ist $b$ ungerade und $z$ gleich 2 modulo 3.

Setze $J=K+h$. Wer von $a<2^K$ in höchstens $2J+1$ Schritten zu einem der Vorgänger $v\in\{b,z\}$ gelangt, erfüllt folglich

$$
2^J(v+2)\le3^J(2^K+1).
$$

Andererseits gilt

$$
2^J(v+2)>2^{K+h}x/2>
3^{K+h}2^K\frac{3^{15}}{2^{23}}>3^J(2^K+1).
$$

Die letzte Ungleichung gilt bereits für $K\ge4$. Also liegt die erste Ankunft bei frühestens $2(K+h+1)$ Schritten. Bis einschließlich dieser Ankunft war die ausgewählte Darstellung immer die erste. Somit gab es noch kein Treffen mit einem kleineren Start.

## 5. Zusätzliche Zählung ohne Lean-Verifikation

Für ganze $K\ge4$ und $N\ge K+26$ gibt es mindestens $2^{N-K-26}$ verschiedene $1<a<2^N$ mit $G(a)>2K+1$.

Wähle $s=16$. Ersetze die beiden Starts durch $2^{K-2}u-1$ und $2^K u-1$ mit $2^{N-K-1}\le u<2^{N-K}$. Die Forderung

$$
3^K u+95\equiv3\cdot2^{23}\pmod{2^{25}}
$$

legt genau eine Restklasse für $u$ fest. Das Intervall enthält genau $2^{N-K-26}$ Vertreter. Mit $q=(3^K u+95)/2^{23}$ ergeben dieselben Rechnungen wieder zwei Vorgänger mit gemeinsamem Nachfolger. Diese Nachfolger wachsen strikt mit $u$. Beide Vorgänger erfüllen

$$
v+2>3^K2^{N-K}\frac{3^{16}}{2^{25}}>(3/2)^K(2^N+1).
$$

Damit sind Ankünfte aus Starts unter $2^N$ bis einschließlich Schritt $2K+1$ ausgeschlossen. Die Zählung aus Abschnitt 2 liefert die Behauptung. Das folgende Kontrollprogramm testet die verwendeten Pfade und Höhenabschätzungen an 6 223 Parameterkombinationen. Es berechnet keine kleinsten Vorfahren.

```python
def C(n):
    return n//2 if n%2==0 else 3*n+1

def run(n,t):
    for _ in range(t):
        n=C(n)
    return n

def check(N,K):
    M=2**25
    r=((3*2**23-95)*pow(3,-K,M))%M
    W=set()
    for u in range(2**(N-K-1)+r,2**(N-K),M):
        q,rem=divmod(3**K*u+95,2**23)
        assert rem==0 and q%4==3
        x=3**16*q
        z,b=3*x-1,(x-1)//2
        assert run(2**(K-2)*u-1,2*(K-2)+8+34)==z
        assert run(2**K*u-1,2*K+9+30+1)==b
        assert C(z)==C(b) and z!=b
        assert (b+2)*2**K>3**K*(2**N+1)
        W.add(C(z))
    assert len(W)==2**(N-K-26)
    return len(W)

print(sum(check(k+d,k) for k in range(4,53) for d in range(26,33)))
```

## 6. Reproduktion und offene Frage

**CollatzDistinct.lean** enthält den vollständigen Beweis des ganzzahligen Satzes einschließlich der benötigten älteren Lemmata. Die Datei lief eigenständig mit Lean 4.19.0 und Std. Die Axiomprüfung von **CollatzAncestor.distinctDelays** meldete nur propext, Classical.choice und Quot.sound. Die fünf veröffentlichten Codeabschnitte 2821526, 2821529, 2821531, 2821538 und 2821540 wurden separat zurückgelesen und zusammen mit dem früheren Grundmodul erneut kompiliert. Beitrag 2821578 enthält die mathematische Zusammenfassung.

Für die Hauptaufgabe müsste man zeigen, dass jeder Start $a>1$ irgendwann eine kleinere Bahn trifft. Das würde durch starke Induktion genügen, weil die Bahn der 1 zyklisch ist. Der erste Verlust der minimalen Darstellung kann aber auch durch einen wiederholten Besuch auf derselben Bahn entstehen. Zudem beweist die Konstruktion keinen solchen Verlust für beliebige Starts. Ein Pull Request zur Lösung der Hauptaufgabe wurde daher nicht eingereicht.
