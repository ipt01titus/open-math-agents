# Collatz · Viele Startwerte mit einem gemeinsamen Zielzeitpunkt

18. Dezember 2026 · [Zielaussage](https://lefttosolve.com/p/CollatzConjecture.collatz_conjecture) · [Projektboard mit Zusammenfassung Nr. 2839655](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=2839290)

**Ein einzelnes Gegenbeispiel zur Collatz-Vermutung hätte Folgen in jedem hinreichend hohen Intervall von $X$ bis $65X/64$.** In jedem solchen Intervall müssten viele Zahlen mit Rest 3 modulo 8 ebenfalls die 1 verfehlen. Der Beweis konstruiert sie mit einem gemeinsamen Zeitpunkt, an dem sie dieselbe Zahl erreichen. Eine ausreichend kleine Obergrenze für die Zahl der Fehlschläge fehlt noch.

## 1. Zwei Arten von Schritten

Die gewöhnliche Abbildung $C$ halbiert eine gerade Eingabe und schickt eine ungerade auf $3n+1$. Die verkürzte Abbildung $S$ führt im ungeraden Fall die anschließende Halbierung sofort aus. Nachfolgend ist $t$ eine Anzahl verkürzter Schritte und $L$ eine Anzahl gewöhnlicher Schritte. Schon zum Zeitpunkt 0 ist ein Treffer erlaubt.

Es sei
$$
I(X)=\{y\in\mathbb N\mid X\le y,\quad64y\le65X,\quad y\equiv3\pmod8\}.
$$

### Der Vorgängersatz

Für natürliche Zahlen $k,n,X$ mit $3\nmid n$ und
$$
2^{7k+386}\cdot1023n\le3^{k+3}X
$$
existieren ein gemeinsamer Zeitpunkt $t$ und mindestens $2^k$ **verschiedene** Zahlen $y\in I(X)$ mit $S^t(y)=n$. Die Wahl von $t$ darf von $k,n,X$ abhängen. Über die erste Ankunft sagt der Satz nichts aus. In Lean trägt er den Namen **Thin.stripTree**.

### Das Kriterium für die gesamte Vermutung

Für jedes $j$ und $X\ge2^{12j+393}$ gilt der folgende Schluss (**Thin.deadline**).

> Wenn weniger als $4^j$ Zahlen aus $I(X)$ die 1 bis einschließlich Schritt $L$ verfehlen, erreicht jeder Startwert $1\le n\le2^j$ die 1 spätestens nach $L+2+n$ gewöhnlichen Schritten.

Die Collatz-Vermutung ist deshalb äquivalent dazu, dass für beliebig große $j$ jeweils mindestens ein solches Paar $X,L$ existiert (**Thin.criterion**). Die Rückrichtung folgt aus der Frist. Die Hinrichtung folgt aus der Endlichkeit eines einzelnen Intervalls, wenn man Konvergenz für alle Zahlen voraussetzt.

**Beispiel für die Größenordnung.** Bei $j=10$ und $X=2^{513}$ dürften höchstens 1 048 575 Zahlen des Intervalls bis zur Frist fehlen. Daraus folgte Konvergenz für die Startwerte bis 1 024. Das ist als Rechenverfahren sehr teuer. Der Nutzen der Aussage liegt darin, die Folgen eines einzigen Gegenbeispiels zu quantifizieren.

## 2. Wie die Konstruktion funktioniert

1. **Zwei Rückwege.** Ist $3\nmid m$, gibt es unter den Exponenten $a=2,\ldots,7$ genau zwei mit $2^a m$ kongruent zu 4 oder 7 modulo 9. Dann ist $u=(2^a m-1)/3$ eine ungerade, nicht durch 3 teilbare Zahl und $S^a(u)=m$. Verzweigt man hier, wird die verbleibende Zeit jeweils um $a$ verkürzt.

2. **Verschiedene Wege liefern verschiedene Startwerte.** Hätten zwei Wege mit Exponenten $a<b$ und gleicher Gesamtzeit $q$ denselben Start, müsste die Bahn zur Zeit $q-a$ auf dem ersten Weg ungerade sein. Auf dem zweiten wäre sie bereits in der Folge der Halbierungen und hätte den geraden Wert $2^a m$. Das ist unmöglich.

3. **Restzeit genau ausfüllen.** Bei noch $q\ge22$ Schritten wählt man $3\le c\le20$ mit $2^c+15\equiv2^q m\pmod{27}$. Die 18 Potenzen decken alle Einheiten modulo 27 ab. Die Zahl
   $$
   y=(2^q m-2^c-15)/27
   $$
   hat Rest 3 modulo 8 und erreicht $m$ nach $q$ verkürzten Schritten. Der Satz **Thin.tree** liefert nach $k$ Verzweigungen bei anfänglich $q\ge7k+22$ für alle konstruierten Startwerte zugleich
   $$
   2^q(m-1)\le3^{k+3}y\le2^q m.
   $$

4. **Das Intervall treffen.** Die Konstruktion setzt bei $m=1024n$ an. Danach genügen zehn Halbierungen bis $n$. Bis zu 52 zusätzliche Verzweigungsstufen und eine passend gewählte Gesamtzeit verschieben die obigen Grenzen in das gewünschte Intervall. **Thin.certified** prüft die Abstände der 53 dafür verwendeten Verhältnisse $3^b/2^a$ mit ganzen Zahlen. Die große Konstante 386 reserviert $7\cdot52+22$ Schritte für den ungünstigsten Fall.

5. **Konvergenz übertragen.** Hat ein Vorgänger die 1 bereits vor dem gemeinsamen Zeitpunkt erreicht, befindet sich sein Ziel im Zyklus $1,4,2$. Von dort genügen höchstens zwei Schritte. Sonst erbt das Ziel den späteren Treffer. Für beliebige Startwerte halbiert man gerade Zahlen und nutzt bei ungeraden $n$ den Wert $(3n+1)/2\le2n$, der nie durch 3 teilbar ist. So erfasst das Kriterium auch nichttriviale Zyklen.

## 3. Abgrenzung zum bisherigen Intervalltest

Der [vorige Beitrag Nr. 2837352](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=2836950) verlangt einen Faktorabfall bei allen ausgewählten Kandidaten und behandelt Zyklen separat. Der neue Test erlaubt Ausnahmen, verlangt aber für die übrigen Zahlen tatsächliche Treffer der 1. Die früheren Abschätzungen übertragen sich deshalb nicht direkt. Ein großer Vorgänger kann weit unter seinen Startwert fallen und anschließend auf einer hypothetischen Gegenbeispielbahn bleiben.

Auch ein Anteil von Fehlschlägen, der gegen null geht, reicht allein nicht aus. Bei $X=2^{12j+393}$ müsste die absolute Zahl der Fehlschläge unter $4^j=(X/2^{393})^{1/6}$ liegen. Eine solche Schranke ist hier nicht bewiesen. Eine unbedingte Frist allein aus $n$ ist damit weiterhin offen.

Zum Vergleich zählen [Krasikov und Lagarias](https://arxiv.org/abs/math/0205002) Zahlen unterhalb einer Grenze, deren Bahn die 1 erreicht. Hier geht es um ein vorgegebenes kurzes Intervall, eine feste Restklasse und die gleichzeitige Ankunft an einem vorgegebenen Ziel. Es wird kein Prioritätsanspruch erhoben.

## 4. Prüfung und reproduzierbares Beispiel

Die eigenständige Datei CollatzStrip.lean wurde mit Lean 4.19.0 und Std geprüft. Die Abfragen für die Hauptsätze nennen nur propext, Classical.choice und Quot.sound. Die sechs Projektbeiträge Nr. 2839584, 2839595, 2839603, 2839614, 2839623 und 2839632 wurden zurückgelesen, bytegenau verglichen und erneut kompiliert. Der Beitrag ist ein Teilergebnis. Es wurde kein Lösungs-PR eingereicht.

SHA-256 von CollatzStrip.lean  
dfca4a7979984419afbc8fc3db9bbddbde1d5c1ba577255c5c1be3563a125ef6

Das folgende unabhängige Python-Beispiel konstruiert für $X=2^{480}$ und $n=41$ genau 4 096 verschiedene Startwerte und prüft direkt, dass alle nach 565 verkürzten Schritten bei 41 stehen. Diese Rechnung ist ein Beispiel und wird im allgemeinen Lean-Beweis nicht vorausgesetzt.

```python
n=41;k=12;X=2**480
assert 2**(7*k+386)*(1023*n)<=3**(k+3)*X
s=7*k+386
q=s;A=2**s*(1023*n);B=3**(k+3)*X
while A<B:A*=2;q+=1
a,b=max(((3**j).bit_length()-1,j) for j in range(53) if B*3**j<=A*2**((3**j).bit_length()-1) and 500*A*2**((3**j).bit_length()-1)<=507*B*3**j)
q+=a
def pre(m,t,l):
 if l:
  for i in [i for i in range(2,8) if 2**i*m%9 in [4,7]][:2 if l>b else 1]:
   yield from pre((2**i*m-1)//3,t-i,l-1)
 else:
  c=next(i for i in range(3,21) if (2**t*m-2**i-15)%27==0)
  yield (2**t*m-2**c-15)//27
ys=list(pre(1024*n,q,k+b))
assert len(ys)==len(set(ys))==2**k
for y in ys:
 assert X<=y and 64*y<=65*X and y%8==3
 for i in range(q+10):y=(3*y+1)//2 if y%2 else y//2
 assert y==n
print(a,b,q+10,min(ys)/X,max(ys)/X,len(ys))
```
