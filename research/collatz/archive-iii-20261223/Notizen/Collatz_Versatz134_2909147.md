# Collatz – Der vollständige Test für 134 zusätzliche Schritte

20. Dezember 2026 · [Projektboard mit Beitrag 2909147 und zehn Lean-Teilen](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=2908890) · [Vorarbeit 2907458](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=2907048)

**Für die untersuchte Familie entscheiden 22 Restklassen, ob eine kleinere Bahn rechtzeitig trifft.** Bei zwölf dieser Klassen reicht ein Versatz von 133 Schritten nicht aus. Mit 134 zusätzlichen Schritten gelingt der Treffer genau beim Übergang zum zweiten Zeitfenster. Damit ist die offene Frage der Vorarbeit für dieses Fenster beantwortet. Die Collatz-Vermutung bleibt offen.

## Voraussetzungen

Die gewöhnliche Collatz-Abbildung $C$ schickt gerade Zahlen auf ihre Hälfte und ungerade Zahlen auf das Dreifache plus eins. Ein Partner zu $x$ bei Frist $L$ und Versatz $D$ ist ein Start $0<y<x$, für den es nichtnegative ganze Zahlen $i,j$ gibt mit

$$ C^i(x)=C^j(y),\qquad i\le L,\quad j\le i+D. $$

Die Frist begrenzt die Schritte von $x$. Die kleinere Bahn darf bis zu $D$ Schritte mehr machen. Die Familie besteht aus natürlichen Zahlen mit

$$ x=3^{40}A,\qquad x+1=2^m w,\qquad 3^m w+1=2^{n+4}v,\qquad m\ge13n+200. $$

Diese Bedingungen erzwingen ungerades $w$. Der Exponent $m$ ist also die genaue Zahl der Zweierfaktoren von $x+1$. Setze $H=2m+2$ und $U=2m+6+2n$. Die neue Klassifikation gilt für **jede** Frist $H\le L\le U$ mit $D=134$.

## Entscheidung ohne Bahnsuche

Man berechnet $a=A\bmod531441$, wobei $531441=3^{12}$. Die folgenden Gruppen sind paarweise disjunkt.

| Bedingung an $a$ | Anzahl | Erster Treffer bei Versatz 134 | Kleinster Versatz für $H\le L\le U$ |
|---|---:|---|---:|
| $a\equiv51508\pmod{59049}$ | 9 | $H$ | 129 |
| $a=380048$ | 1 | 1 | 134 |
| $a$ in der Liste unten | 12 | $H$ | 134 |
| alle übrigen | 531.419 | kein Treffer bis $U$ | größer als 134, falls ein Treffer möglich ist |

Die zwölf weiteren Reste sind

$$38631,\ 56455,\ 130660,\ 149923,\ 154054,\ 176167,$$
$$178921,\ 193663,\ 291002,\ 372646,\ 382474,\ 501796.$$

Die früheren Ergebnisse liefern die Schranken bei Versatz bis 133 und den Test bis $H-1$. Der neue Satz **Thin.decideAG** liefert den Test für 134 ab $H$. **Thin.firstAG** zeigt für jede positive Frist bei den 21 später treffenden Klassen, dass genau die Fristen ab $H$ ausreichen. Schritt null kann bei keiner dieser Startzahlen ein Treffer sein. Jede positive durch 3 teilbare Zahl hat nur ihren doppelten Wert als direkten Vorgänger, und dieser ist wieder durch 3 teilbar.

**Beispiel.** Setze $m=200$, $n=0$, $a=38631$. Die erste Zeile der Datei `extended.csv` gibt ein konkretes Paar. Bis Schritt 401 gibt es keinen Partner mit Versatz 134. Bei Schritt 402 trifft genau ein Partner nach 536 Schritten. Auch bis Schritt 406 ist kein Versatz bis 133 ausreichend.

Jede Restklasse ist für festes zulässiges $m,n$ unendlich oft realisierbar. Der chinesische Restsatz verbindet $x\equiv3^{40}a\pmod{3^{52}}$ mit $x\equiv-1-2^m(3^m)^{-1}\pmod{2^{m+n+4}}$. Die Differenz aufeinanderfolgender Lösungen beträgt $3^{52}2^{m+n+4}$. Insbesondere lässt sich jeder gerade erste Treffschritt $H\ge402$ mit minimalem Versatz 134 im zweiten Fenster realisieren. Man nimmt $m=H/2-1$, $n=0$ und einen der zwölf Reste.

## Alle Partner und ein Test in 135 Schritten

Für einen gegebenen positiven Start $y<x$ zeigt **Thin.shortcutAG** die Äquivalenz zum folgenden Test.

$$ C^{135}(y)=3x+1\quad\text{oder}\quad C^t(y)=3x+2\quad\text{für ein }0\le t\le135. $$

Diese 135 Schritte betreffen allein den vorgeschlagenen Partner. Sie können einen Treffer erkennen, der auf der Bahn von $x$ erst sehr viel später stattfindet. Sie sind keine allgemeine Frist für das Erreichen der 1.

**Thin.formulaAG** gibt alle Partner direkt an. Setze $T=28+2^{69}A$. Für alle drei Zeilen sind exakte ganzzahlige Divisionen erforderlich.

| Typ | Parameter | Formel |
|---|---|---|
| P | $p=10,11,12$ | $y+1=2^p T/3^p$ |
| E | $0\le h\le12$ | $t=T/3^h$, $b=(2^{h+1}t-1)/3^{12-h}$, $y+1=2^{12-h}b$ |
| Z | $z=27,31,41,55$ | $y+1=2^{12}(z+1+2^{70}A)/3^{12}$ |

Typ E enthält eine gerade Eingabe unter den ersten 13 verkürzten Schritten. Die übrigen zwölf sind ungerade, davon $h$ nach der geraden Eingabe. Das erklärt den zweiten Parameter in der CSV.

Die Zählung aller Restklassen ergibt 18 Klassen mit einem, zwei mit zwei, eine mit drei und eine mit fünf Partnern. Bei $a=228655$ treten P10, P11, P12, E12 und Z55 gemeinsam auf. Die Formeln liefern verschiedene Werte. Multipliziert man $y+1$ mit $3^{12}$, haben die drei P-Formeln verschiedene Koeffizienten von $A$, die paarweise um mehr als $2^{75}$ getrennt sind. Auch der Abstand zum gemeinsamen Koeffizienten $2^{82}$ von E und Z übersteigt $2^{75}$. Alle konstanten Terme haben Betrag unter $2^{20}$ und $A\ge1$. Bei gleicher Steigung unterscheiden sich die E-Konstanten $2^{12}\cdot56-2^{12-h}3^h$ untereinander, da der subtrahierte Term strikt wächst. Unter den Z-Konstanten $2^{12}(z+1)$ wäre eine Überschneidung nur für $h=0$ und $z=54$ möglich. Dieser Fall ist bereits E0 und wurde aus Z entfernt.

## Weshalb der Ausschluss funktioniert

Für die verkürzte Abbildung $S$ wird bei ungerader Eingabe die Halbierung direkt mit ausgeführt. Die bisherigen Größen- und Zeitgrenzen lassen bei Versatz 134 einen längeren Abschnitt zu. Für 70 verkürzte Schritte bleiben die kleinen Restwerte 27, 31, 41, 54, 55, 73 und 97. Eine Größenabschätzung schließt 97 aus.

Bei 73 wäre nach dem ersten Anstieg neben $V=C^{2m}(x)$ ein Wert $B$ mit $B+1=9(V+1)$ nötig. Aus $V+2=2^{n+4}v$ folgt $B+10=9\cdot2^{n+4}v$. Solange der Zweierfaktor reicht, durchlaufen die abzuziehenden Konstanten unter $S$ die Folge $10,5,7,10,\ldots$. Bei der geforderten Übereinstimmung der führenden Terme bliebe somit eine Differenz von mindestens vier. **Thin.cycleAG**, **Thin.forceAG** und **Thin.forbidAG** schließen diesen Fall formal aus. Der Restwert 54 steckt schon in Typ E. Die umgekehrte Richtung folgt aus den expliziten Bahnen zu $3x+1$ und $3x+2$.

## Grenzen und Überprüfung

Für $A\equiv0\pmod{531441}$ scheitert der Test zum Beispiel immer. Für die 531.419 ausgeschlossenen Restklassen bleibt offen, wann ein späterer Treffer oder ein Treffer mit höherem Versatz garantiert ist. Die Zählung betrifft nur diese Familie und gibt keinen Anteil an allen positiven Startzahlen an.

Der veröffentlichte Code wurde aus den zehn Boardbeiträgen rekonstruiert, byteweise verglichen und erneut mit Lean 4.19.0 kompiliert. Die Axiomberichte nennen höchstens `propext`, `Classical.choice` und `Quot.sound`. Die Äquivalenzen sind in Lean bewiesen. Die zusammengefasste Zählung, die Unterscheidung der Formeln und die Folgerung aus dem chinesischen Restsatz sind hier zusätzlich als elementare Auswertung erläutert. Das unabhängige Python-Programm prüft sämtliche Reste sowie 180 konkrete Bahnpaare für sechs Kombinationen von $m,n$. Die vollständigen Dezimalzahlen in der CSV sollten als Text importiert werden.

Im entpackten Archiv lassen sich mit Lean 4.19.0 und Python 3.9 oder neuer alle Schritte wiederholen.

```bash
ulimit -s 65536
export LEAN_PATH=.
for f in CollatzSplice CollatzPairs CollatzRigidity CollatzArbitrary CollatzLog CollatzCritical CollatzBounds CollatzMinima CollatzClassify CollatzExtended
do
  lean -j1 -s65536 -o "$f.olean" "$f.lean" || exit 1
done
python3 verify.py
```
