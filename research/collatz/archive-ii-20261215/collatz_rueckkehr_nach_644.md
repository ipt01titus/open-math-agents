# Rückkehr und Treffen nach dem Abstieg in Schritt 644

C halbiert gerade natürliche Zahlen und schickt ungerade x auf 3x+1. Für die bereits untersuchten Starts N(t)=27+4096·3^251·(v+2^383 t), t≥0, ist v die kleinste nichtnegative Lösung von
3^240(138+19683·3^251 v) ≡ 2^240 modulo 2^383. Nach 21 gewöhnlichen Schritten steht die Bahn bei 137+19683·3^251·(v+2^383 t). Es folgen 240 ungerade Schritte mit ihrer jeweiligen Halbierung und 143 weitere Halbierungen. Die Werte nach diesen insgesamt 644 Schritten haben die Form X(t)=B+M t, M=3^500. Im Folgenden ist nur ihre Restklasse wichtig.

**Zwei Ausschlüsse.** Für alle s,t≥0 gilt:

1. Für 1≤j≤405 ist C^j(X(t)) ungleich X(s).
2. Für 0≤i,j≤313 ist C^i(X(t))=C^j(X(s)) nur möglich, wenn i=j und t=s.

Auch die ursprünglichen Starts N(s) selbst sind nach dem ersten Schritt unerreichbar: Sie sind durch 3 teilbar, während 3N(t)+1 teilerfremd zu 3 ist und beide Collatz-Schritte diese Eigenschaft erhalten. Aussage 1 betrifft die anspruchsvollere Rückkehr in die Klasse der **Abstiegswerte** X(s).

## Rationale Referenz für die Restklasse

Setze d=2^382 und A=(138·3^240−2^240)/2. A ist ungerade. Aus der Formel für den Abstieg folgt dB≡A modulo M. Wir werten Schrittfolgen versuchsweise bei r=A/d aus; die Entscheidung „gerade oder ungerade“ übernehmen wir dabei vom ganzzahligen Startwert. Der rationale Wert liegt zwischen 22 und 23.

Ein Wort mit e Halbierungen und p ungeraden Schritten gibt F(x)=(3^p x+c)/2^e mit ganzem c≥0. Jedes Bild F(r) hat in vollständig gekürzter Form den Nenner 2^(382+e), weil der Zähler 3^p A+d c ungerade ist. Ferner gilt bei einem Startwert X(t) die Kongruenz d 2^e F(X(t)) ≡ 3^p A+d c modulo M.

## Rückkehr bis Schritt 405

Bei einer Rückkehr muss M die Differenz von 3^p A+d c und 2^e A teilen. Beide Zahlen sind positiv und kleiner als M. Für die erste Schranke beachte: Zum Summanden von c aus dem i-ten ungeraden Schritt (i von 1 bis p) tragen alle davor erfolgten Halbierungen und die danach erfolgten Verdreifachungen bei. Nach diesem ungeraden Schritt sind mindestens p−i Halbierungen nötig, um die weiteren ungeraden Schritte zu trennen. Daher ist der Summand höchstens 2^(e−p+i)·3^(p−i). Die Summe ist für p≥1 kleiner als 2^(e+1)(3/2)^p ≤ 2^(e+p+1), und für p=0 gilt c=0. Wegen e+p≤405 und p≤203 genügen also die unten geprüften zwei Ungleichungen.

Die beiden Zahlen müssten gleich sein. Für e>0 ist die erste ungerade und die zweite gerade. Bei e=0 ist der einzige mögliche nichtleere Weg ein ungerader Schritt, und 3A+d>A. Dies beweist Aussage 1.

## Treffen zwischen zwei Starts bis Schritt 313

Bei einer Begegnung lässt sich die Kongruenz der beiden rationalen Referenzbilder mit dem gemeinsamen Nenner d·2^max(e,e') ganzzahlig vergleichen. Jedes Referenzbild ist positiv. Für einen Weg mit p≥1 ungeraden Schritten lässt sich ein oberer Wert gewinnen, indem alle Halbierungen außer der einen zwischen aufeinanderfolgenden ungeraden Schritten weggelassen werden. Beide erlaubten affinen Funktionen sind monoton. Der so erhaltene Wert ist 2(3/2)^p(r+1)−2. Bei p=0 reicht r. Unter den beiden Uhrgrenzen gilt p,p'≤157 und max(e,e')≤313. Der gemeinsame Nenner mal jedem Referenzbild bleibt damit kleiner als M (Prüfung unten). Kongruenz erzwingt Gleichheit in den rationalen Zahlen.

Die exakten Zweiernenner erzwingen e=e'. Dann folgt 2^382 | (3^p−3^p')A. Die Potenzen 3^p modulo 2^382 sind für 0≤p≤157 paarweise verschieden (Prüfung unten), also p=p' und danach c=c'. Die beiden affinen Ausdrücke sind identisch und injektiv. Eine Begegnung erzwingt deshalb X(t)=X(s), also t=s und wegen gleicher Schrittzahlen i=j.

## Zusätzliche Folgerung für die Uhren der ursprünglichen Starts

Falls zwei verschiedene N(t),N(s) bei Uhren i,j zusammenkommen und min(i,j)≤644 ist, kann man beide um 644−min(i,j) Schritte weiterschalten. Dann steht die eine Bahn bei ihrem Wert X, die andere |i−j| Schritte hinter ihrem Wert X. Bei i=j wären die beiden X gleich. Sonst liefert Aussage 1 die notwendige Bedingung |i−j|≥406. Diese Bedingung gilt für Treffen zweier Familienmitglieder. Ein kleinerer Vergleichsstart außerhalb der Familie ist frei davon.

## Reproduktion der Zahlenvergleiche (Python 3)

```python
M = 3**500
d = 2**382
A = (138*3**240 - 2**240)//2
assert A % 2 == 1 and 22*d < A < 23*d
assert 3**203*A + d*2**406 < M
assert 2**405*A < M
assert 2**313 * (2*3**157*(A+d) - 2*d*2**157) < M*2**157
assert len({pow(3,p,d) for p in range(158)}) == 158

mod = 2**383
v = (2**240-138*3**240) * pow(19683*3**491,-1,mod) % mod
n = 27 + 4096*3**251*v
x, stride = n, 2**395*3**251
for _ in range(644):
    assert stride % 2 == 0
    x,stride = ((3*x+1,3*stride) if x%2 else (x//2,stride//2))
assert stride == M and 0 < x < M and (d*x-A) % M == 0
```

Die Schranken 405 und 313 sind bewiesene Ausschlusszeiten; ihre Optimalität bleibt offen. Der allgemeine Beweis der Collatz-Vermutung bleibt offen.
