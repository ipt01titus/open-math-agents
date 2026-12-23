# Zwei Anstiege verlängern die Wartezeit auf ein Collatz-Treffen

**18. Dezember 2026 · [Projektbeiträge 2818115, 2818120, 2818192 und 2818250](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=2817916)**

Eine Frist von $2\log_2 a$ Schritten reicht nicht für jeden Start $a>1$, um eine kleinere Bahn zu treffen. Jetzt lässt sich auch **jeder feste Zuschlag** zu dieser Frist ausschließen. Wie viel Zeit eine kleinere Bahn bis zum Treffen brauchen darf, spielt dabei keine Rolle.

## 1. Die Aussage und ihre Reichweite

Sei $C(x)=x/2$ für gerade positive ganze Zahlen, sonst $C(x)=3x+1$. Für $a>1$ setzen wir

$$
G(a)=\min\{i\ge0:\exists\,0<b<a,\ j\ge0,\ C^i(a)=C^j(b)\}
$$

mit Wert unendlich, wenn es kein Treffen gibt. Die [Lean-Hauptaufgabe](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Wikipedia/CollatzConjecture.lean#L53) verlangt das Erreichen der 1 für alle positiven Starts. Für 1 genügen null Schritte. Bei der verkürzten Abbildung fallen nach ungeraden Schritten nur gerade Werte größer als 1 weg, und 1 kehrt nach zwei verkürzten Schritten zurück. Die Formulierungen sind äquivalent. Ebenso wäre die Endlichkeit von $G(a)$ für jedes $a>1$ hinreichend, weil die kleinere Bahn nach starker Induktion die 1 erreicht und sie immer wieder besucht.

**Verifizierter Satz.** Für alle ganzen $s\ge6$ und $L\ge2$ gibt es ganze $K,a$ mit

$$
L\le K<L+2^{s+1},\qquad 1<a<2^K,\qquad
G(a)>2K+2s-10.
$$

Mit $L=2^{s+1}$ folgt $s=\lfloor\log_2 K\rfloor-1$. Gegenüber der [bisherigen Grenze](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=2814548) von $2K$ wächst der Zuschlag für diese Auswahl also wie $2\lfloor\log_2 K\rfloor-12$. Für jede Konstante $c$ kann man $2s-10>c$ wählen. Dann gilt $G(a)>2\log_2 a+c$.

Das Ergebnis betrifft jeweils mindestens einen Start **unterhalb** von $2^K$. Der Start muss weder in der oberen Hälfte des Intervalls liegen noch mit jedem neuen $K$ wechseln. Es bleibt offen, ob $G(a)$ immer endlich ist.

## 2. Der zweite Anstieg

Wähle $K$ so, dass $3^K+7=2^{s+3}q$ für ein positives ganzes $q$. Das gelingt in jedem Intervall der genannten Länge. Für $s=0$ genügt ein gerades $K$. Durch wiederholtes Quadrieren folgt

$$
3^{2^{s+1}}=1+2^{s+3}u_s,\qquad u_s\text{ ungerade}.
$$

Am Anfang ist $u_0=1$, danach $u_{s+1}=u_s+2^{s+2}u_s^2$. Ist $q$ ungerade, erhöht man $K$ um $2^{s+1}$. Das verändert $q$ um die ungerade Zahl $3^K u_s$. Ist $q$ gerade, behält man $K$ bei. In beiden Fällen lässt sich die nächste Zweierpotenz abspalten.

Die Bahn ab $2^K-1$ enthält nun die folgenden drei Abschnitte.

| Abschnitt | Gewöhnliche Schritte | Endwert |
|---|---:|---|
| Erster Anstieg | $2K$ | $3^K-1$ |
| Drei Halbierungen | $3$ | $2^s q-1$ |
| Zweiter Anstieg | $2s$ | $y_K=3^s q-1$ |

Bei jedem Anstieg wird die Identität $C^{2r}(2^r q-1)=3^r q-1$ verwendet. Die Zahl $y_K$ ist ein Zielwert. Sie muss kein lokales Maximum der gewöhnlichen Bahn sein.

**Warum ein früheres Treffen ausgeschlossen ist.** Für jede Eingabe gilt $2(C^2(x)+2)\le3(x+2)$. Eine ungerade Eingabe liefert einen Wert gleich 1 modulo 3. Weil $y_K\equiv2\bmod3$, ist ein ungepaarter letzter Schritt zu diesem Ziel eine Halbierung. Wer von $x<2^K$ in höchstens $2J+1$ Schritten ankommt, erfüllt daher

$$
2^J(y_K+2)\le3^J(2^K+1).
$$

Für $J=K+s-6$ liefert aber die Konstruktion

$$
2^J(y_K+2)>\frac{729}{512}\,3^J\,2^K>3^J(2^K+1),
$$

da $K\ge2$. Also beträgt die Ankunftszeit mindestens $2(K+s-5)$.

Sei $a$ der kleinste positive Start, der $y_K$ erreicht. Die Bahn von 1 bleibt unterhalb des Zielwerts. Daher gilt $1<a<2^K$. Ist $C^t(a)=y_K$, würde jedes Treffen mit einer kleineren Startbahn bei $i\le t$ deren Ankunft bei $y_K$ nach $j+t-i$ Schritten erzwingen. Das widerspricht der Minimalität von $a$.

## 3. Was bei wiederholten Startwerten passiert

**Verifizierte Abstandsregel.** Bei festem $s$ müssen zwei Besuche von Zielwerten mit Exponenten $K\ge L$ auf einer Bahn mindestens $L-1$ Schritte auseinanderliegen. Die Reihenfolge der Besuche ist beliebig.

Setze $D=2^{s+3}$, $A=7\cdot3^s-D$ und $M=3^{s+L}$. Dann ist $A$ positiv und ungerade. Jeder Zielwert erfüllt $D y_K=A+3^{s+K}$. Starte bei einem solchen Wert und schreibe $fD C^d(y_K)=R+M q'$ mit anfänglich $f=1$, $R=A$. Beim Halbieren verdoppelt sich $f$, beim ungeraden Schritt wird $R$ durch $3R+fD$ ersetzt. So bleibt $R$ ungerade und es gilt

$$
R+fD\le3^d(A+D),\qquad f\le3^d.
$$

Bei einem weiteren Besuch wäre $R\equiv fA\bmod M$. Für $d>0$ sind beide Zahlen verschieden. Nach einer Halbierung ist $fA$ gerade, andernfalls gilt $f=1$ und $R>A$. Somit ist $3^d(A+D)\ge M$. Wegen $A+D=7\cdot3^s$ folgt $d\ge L-1$.

**Informelle Folgerung.** Wähle $L\ge2^{s+1}$ und $m=\lfloor L/2^{s+1}\rfloor$. In $[L,2L)$ gibt es $m$ disjunkte aufeinanderfolgende Blöcke der Länge $2^{s+1}$. Wähle in jedem einen passenden Exponenten. Die zugehörigen Ziele sind wegen ihrer Formel verschieden. Verteilen sie sich auf $r$ verschiedene kleinste Vorfahren, so erreicht einer davon mindestens $\lceil m/r\rceil$ Ziele. Ordnen wir dessen erste Besuche zeitlich, folgt

$$
G(a)>2L+2s-10+(\lceil m/r\rceil-1)(L-1).
$$

Wäre $G(a)\le2\log_2 a+c$ bis auf endlich viele Ausnahmen, dann wähle $s$ fest mit $2s-10>c$. Sämtliche Zeugen lägen unter den endlich vielen Ausnahmen. Für unbeschränkt große $L$ müsste dieselbe Bahn dann Zielwerte unter $3^{2L+s}$ erst nach mindestens einem konstanten Vielfachen von $L^2$ Schritten erreichen. Ihre Werte wären unbeschränkt. Da jede Wiederholung bei einer deterministischen Abbildung einen periodischen Rest erzeugt, würde diese Bahn gegen unendlich gehen. Der Beweis schließt diese Möglichkeit nicht aus.

## 4. Prüfung und Reproduktion

Die Datei **CollatzDelay.lean** enthält die benötigten früheren Lemmata und die beiden neuen Module. Sie wurde als eigenständige Datei mit Lean 4.19.0 und Std geprüft. Die neuen Sätze heißen **delayInterval**, **longDelay**, **spacing** und **peakSpacing**. Bei allen vier meldet die Axiomprüfung ausschließlich propext, Classical.choice und Quot.sound. Die Projektbeiträge wurden zurückgelesen und ihr Code erneut kompiliert. Für die ungelöste Hauptaufgabe gab es keinen Pull Request.

Die folgende Rechnung bestimmt die Exponenten und kontrolliert die Höhenungleichung mit ganzen Zahlen. Sie berechnet nicht die kleinsten Vorfahren.

| $s$ | Gewähltes $K$ | Bisher bis Schritt | Jetzt bis einschließlich Schritt |
|---:|---:|---:|---:|
| 6 | 174 | 348 | 350 |
| 8 | 686 | 1 372 | 1 378 |
| 10 | 3 246 | 6 492 | 6 502 |
| 16 | 132 270 | 264 540 | 264 562 |
| 18 | 787 630 | 1 575 260 | 1 575 286 |

```python
def exponent(s,L):
    k=L+L%2
    for i in range(s):
        if (pow(3,k,2**(i+4))+7) % 2**(i+4):
            k+=2**(i+1)
    assert L<=k<L+2**(s+1) and (pow(3,k,2**(s+3))+7)%2**(s+3)==0
    return k
for s in range(6,19):
    K=exponent(s,2**(s+1))
    q=(3**K+7)//2**(s+3)
    assert 8*(2**s*q-1)==3**K-1
    y=3**s*q-1
    assert 2**(s+3)*(y+1)==3**s*(3**K+7)
    assert (y+2)*2**(K+s-6)>3**(K+s-6)*(2**K+1)
    print(s,K,2*K+2*s-10,y.bit_length())
```
