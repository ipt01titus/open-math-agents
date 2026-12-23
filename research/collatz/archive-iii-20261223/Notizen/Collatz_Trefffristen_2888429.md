# Collatz – Der erste Treffer nach einer langen Halbierungsfolge

19. Dezember 2026 · [Projektbeitrag 2888429 mit Lean-Code](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=2888100) · [Vorarbeit 2884413](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=2883859)

**Für vier Startwerte der untersuchten Mersenne-Familie lässt sich die früheste Begegnung mit einer kleineren Bahn genau bestimmen.** Sie erfolgt jeweils einen Schritt nach dem Fenster, das der letzte Beitrag ausgeschlossen hatte. Für 81 Parameterwerte haben wir außerdem eine garantierte Frist, die sich auf unendlich viele weitere Startwerte übertragen lässt. Die allgemeine Collatz-Vermutung bleibt offen.

## Ein Beispiel mit einer scharfen Frist

Der gewöhnliche Schritt $C$ halbiert gerade Zahlen und schickt ungerade Zahlen $x$ auf $3x+1$. Ein Treffer bis zur Frist $B$ mit Zeitversatz $D$ bedeutet

$$
T_x(B,D)\iff \exists y,i,j\in\mathbb N:\quad 0<y<x,\quad i\le B,\quad j\le i+D,\quad C^i(x)=C^j(y).
$$

Die kleinere Bahn darf beliebig viel früher ankommen. Bei $D=0$ darf sie höchstens so viele Schritte benötigen wie die größere Bahn.

Für $m=2^{26}-1=67\,108\,863$ und $x=2^m-1$ gilt

$$
C^{134\,217\,756}(x)
=C^{134\,217\,744}\left(2^{m-12}-1\right).
$$

Keine kleinere positive Bahn trifft die Bahn von $x$ bei einem früheren Schritt $i$, solange $j\le i+19$ gilt. Die konkrete kleinere Bahn benötigt zwölf Schritte weniger. Das ist eine Aussage über den Treffzeitpunkt, keine Behauptung über den ersten Besuch bei 1.

**Thin.sharpX** liefert den allgemeinen Satz für diese vier Fälle. Setze $m=2^{6n+8}-1$ und $x=2^m-1$. Dann gilt für jedes $D\le19$ und alle Fristen $B$

$$T_x(B,D)\iff B\ge 2m+6n+12$$

für $n\in\{3,10,141,168\}$. Die folgenden Werte geben jeweils einen konkreten kleineren Start $y=2^{m-d}-1$ an. Der Treffer hat $j=i-d$.

| $n$ | $s=6n+10$ | $d$ | erster Schritt $i$ |
|---:|---:|---:|---:|
| 3 | 28 | 12 | $2m+30$ |
| 10 | 70 | 36 | $2m+72$ |
| 141 | 856 | 420 | $2m+858$ |
| 168 | 1018 | 504 | $2m+1020$ |

Der frühere Satz **Thin.mersenneW** schließt Treffer bis einschließlich $2m+6n+11$ aus, sofern $n$ nicht den Rest 45 modulo 81 hat. Keiner der vier Parameter hat diesen Rest. Der neue Satz **Thin.nextX** liefert den Treffer im unmittelbar folgenden Schritt.

## Eine explizite Rückführung für 81 Familien

Zu jedem $0\le n<81$ enthält Familien.csv ein geprüftes Tripel $(d,h,o)$. Für beliebige natürliche $t,u$ setze

$$
m=2^{6n+8}-1+2^{h-2}t,\qquad x=2^m(1+2^h u)-1.
$$

Mit $y=\lfloor x/2^d\rfloor$ und $i=2m+h+o$ beweist **Thin.familyX**

$$0<y<x,\qquad C^i(x)=C^{i-d}(y),\qquad i\le2m+12\,849.$$

Die einheitliche Schranke verwendet den größten Tabellenwert von $h+o$. Die einzelne Zeile liefert meist eine frühere Frist. Für $n=0$, $t=u=0$ trifft $2^{255}-1$ zum Beispiel nach 631 Schritten die Bahn von $2^{242}-1$, die dafür 618 Schritte braucht. Hier wurde keine Minimalität bewiesen.

**Die 81 Einträge lassen sich nicht allein mit der früheren Periodenrechnung auf alle $n$ übertragen.** Die Periodizität modulo 81 betrifft den früheren Test vor dem Ende der Halbierungsfolge. Die späteren Begegnungen hängen von anderen Resten ab. Die unendliche Erweiterung erfolgt über $t$ und $u$.

### Warum eine endliche Rechnung unendlich viele Fälle abdeckt

Nach $2m$ beziehungsweise $2(m-d)$ Schritten erreichen die beiden Bahnen die Werte $U$ und $V$ mit $U+1=3^d(V+1)$. Der verkürzte Schritt $S$ halbiert nach einem ungeraden Schritt sofort. Die ersten $h$ Paritäten hängen nur vom Rest modulo $2^h$ ab. Bei $a$ ungeraden Schritten gilt

$$S^h(r+2^h b)=S^h(r)+3^a b.$$

Für $r=V\bmod 2^h$ vergleicht **Thin.liftX** die Repräsentanten $r$ und $3^d(r+1)-1$. Sie haben nach $h$ verkürzten Schritten denselben Endpunkt und dabei $o+d$ beziehungsweise $o$ ungerade Schritte. Die zusätzlichen Terme sind somit beide $3^{o+d}b$. Die Identität gilt für sämtliche Anhebungen. Die Kongruenz $3^{2^{h-2}}\equiv1\pmod{2^h}$ erhält den benötigten Rest bei den angegebenen Änderungen von $m$ und $u$.

**Thin.laterX** erlaubt denselben Test auch nach einem späteren Besuch eines Wertes $x$ von einem Start $N$ aus. Die Bedingung $x+1\le2^dN$ sichert, dass der konstruierte Partner kleiner als der ursprüngliche Start $N$ ist.

## Der Schritt nach der Halbierungsfolge

Sei $x+1=2^m w$ mit $m\ge2$. Schreibe $3^{m+1}w-1=2^s Z$ mit ungeradem $Z$. Für die 48 Werte von $s$ in Halbierungen.csv zeigt **Thin.coverX** für jedes passende $w$ einen Treffer spätestens bei $2m+s+2$ mit $D=0$.

Nach $2m+s+1$ Schritten steht die Bahn bei $Z$. Für das zu $s$ gehörende $d$ gibt es zwei Fälle.

- Bei $m\le d$ gilt $s\ge m+2$. Aus $3^m\le4^m$ folgt $4Z<3(x+1)$. Wegen $x\ge3$ ist $Z<x$. Das ist bereits ein Abstieg.
- Bei $m>d$ wähle $y=2^{m-d}w-1$. Nach $2(m-d)$ Schritten steht seine Bahn bei $v-1$ mit $v=3^{m-d}w$. Die Gleichung $3^{d+1}v=2^s Z+1$ bestimmt $v$ modulo $2^s$. Der geprüfte Repräsentant $r$ hat $3^{d+1}r=2^s z+1$. Für $v=r+2^s t$ gilt daher $Z=z+3^{d+1}t$. Nach $s$ verkürzten Schritten von $r-1$ ergibt sich $3z+1$ mit genau $d+2$ ungeraden Schritten. Die Anhebung ergibt $3Z+1$, also den nächsten Wert der größeren Bahn. Die kleinere Bahn braucht insgesamt $2m+s+2-d$ Schritte.

Der Satz **Thin.boundaryX** kombiniert dieses Ergebnis unter den Größen- und Restklassenbedingungen der Vorarbeit mit deren vollständigem Test für das frühere Fenster. Die 48 Werte bilden eine hinreichende Liste. Eine vollständige Klassifikation aller $s$ ist offen.

## Prüfung und Reichweite

Der [Zielsatz](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Wikipedia/CollatzConjecture.lean#L53) verlangt einen Besuch bei 1 für jeden positiven Start. Bei 1 genügt Schritt null. Die [verkürzte Variante](https://www.erdosproblems.com/1135) überspringt nur Zwischenwerte größer als 1 und kehrt auch von 1 wieder zu 1 zurück. Eine Begegnung mit einer kleineren Bahn überträgt deren Konvergenz. Für den Gesamtbeweis per starker Induktion müsste ein solches Argument für jeden Start größer als 1 gelten. Diese Abdeckung fehlt.

Die Projektbeiträge #2888279 #2888282 #2888284 #2888289 #2888296 #2888308 #2888418 wurden veröffentlicht und auf dem öffentlichen Board überprüft. Die Literaturprüfung ergab keinen bestätigten Gesamtbeweis. Zenodo war nicht zugänglich. Eine Neuheit gegenüber der gesamten Literatur wird nicht beansprucht.

Die eigenständige Datei CollatzSplice.lean enthält die positiven Resultate einschließlich der beiden endlichen Zertifikate und benötigt nur Lean 4.19.0 mit Std. Für die Minimalität benötigt man zusätzlich die negative Schranke aus der Vorarbeit. Der Ordner Projekt enthält den entsprechenden vollständigen Modulaufbau. Beide Fassungen sind getrennt zu prüfen, weil sie Definitionen gemeinsam haben.

Im entpackten Verzeichnis unter Bash

```bash
ulimit -s 65536
lean -j1 -s65536 CollatzSplice.lean
python3 verify.py
cd Projekt
export LEAN_PATH=.
for f in CollatzExact CollatzSingle CollatzBands CollatzLag CollatzRepair CollatzForest CollatzRamp CollatzFold CollatzTail CollatzThreshold MainX Sharp
do
  lean -j1 -s65536 -o "$f.olean" "$f.lean" || exit 1
done
```

Die Python-Prüfung ab Version 3.8 kontrolliert alle 81 Tabellenzeilen und 48 Restgleichungen mit ganzen Zahlen. Sie berechnet zusätzlich zwei Mersenne-Beispiele und 48 weitere Bahnpaare direkt. Die universellen Aussagen beruhen auf Lean. Es wurde kein Lösungs-PR eingereicht.
