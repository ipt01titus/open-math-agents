# Collatz und die Lücken zwischen konvergenten Startwerten

18. Dezember 2026 · [Projektbeitrag 2849960 samt Beweiscode](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=2849536) · [Vorarbeit 2846796](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=2846318)

**Die Collatz-Vermutung bleibt offen.** Mit Lean haben wir gezeigt, dass ein einzelnes Gegenbeispiel in jedem hinreichend hohen Intervall der Form $[X,63X/62]$ viele voneinander getrennte Blöcke von Gegenbeispielen erzwingen würde. Die Blocklänge darf man beliebig vorgeben. Die nötige Mindesthöhe hängt davon ab.

## Die genaue Aussage

Wir arbeiten mit der gewöhnlichen Abbildung $C$, die gerade Zahlen halbiert und ungerade Zahlen auf $3n+1$ schickt. Ein Startwert konvergiert hier, wenn er nach endlich vielen Schritten die 1 erreicht. Ein Block umfasst die ganzen Zahlen $x,x+1,\ldots,x+k$. Die Indizes $k,j,L$ sind nichtnegative ganze Zahlen und $X$ ist eine positive ganze Zahl.

Zu jedem festen $k$ gibt es eine Konstante $H(k)$. Für $X\ge 2^{40j+H(k)}$ gilt Folgendes.

- **Dauerhafte Gegenbeispiele.** Erreicht mindestens ein $n$ mit $1\le n\le 2^j$ niemals die 1, so enthält $[X,63X/62]$ mindestens $2^{21j}$ paarweise disjunkte Blöcke der Länge $k+1$, deren sämtliche Mitglieder niemals die 1 erreichen. Der Satz heißt `Thin.permanentPacked`.
- **Endlicher Test.** Kann man in demselben Intervall keine $2^{21j}$ disjunkten Blöcke finden, in denen jeder Start die 1 bis einschließlich Schritt $L$ verfehlt, dann erreichen alle positiven $n\le 2^j$ die 1 bis Schritt $L+j+4$. Der Satz heißt `Thin.runsPacked`. Hier kann dieselbe Wahl von $H(k)$ verwendet werden.

**Was für einen Beweis reichen würde.** Es genügt, eine feste Blocklänge zu finden, für die in beliebig hoch gelegenen Intervallen dieser Form jeder vollständig enthaltene Block mindestens einen konvergenten Startwert hat. Gäbe es ein Gegenbeispiel, könnte man $j$ so groß wählen, dass es höchstens $2^j$ ist. Der erste Satz widerspräche der geforderten Eigenschaft für alle ausreichend großen $X$. Umgekehrt folgt die Eigenschaft sofort aus Collatz. Diese Äquivalenz ist `Thin.boundedGaps`.

Für festes $k$ und großes $X$ ergibt die Wahl $j=\lfloor(\log_2 X-H(k))/40\rfloor$ bei einem festen Gegenbeispiel mindestens $2^{-21-21H(k)/40}X^{21/40}$ disjunkte Blöcke. Diese rechnerische Folgerung aus dem Lean-Satz zeigt die Grenze der Methode. Die erzwungene Mindestzahl wächst langsamer als die Intervalllänge. Selbst wenn die konvergenten Starts natürliche Dichte eins hätten, wäre diese Untergrenze damit vereinbar. Es fehlt eine unabhängige Kontrolle der Lücken oder der Zahl erfolgloser Blöcke. Eine garantierte Frist allein aus $n$ ist damit noch nicht gewonnen.

## Warum aus einzelnen Startwerten ganze Blöcke werden

1. Die verkürzte Abbildung $S$ fasst bei ungeradem Eingang den Schritt $3n+1$ und die unmittelbar folgende Halbierung zusammen. Für jedes $k$ konstruieren wir $t,r$, sodass für alle $z\ge0$ die Zahlen $r+2^t z+i$ mit $0\le i\le k$ nach $t$ verkürzten Schritten denselben Wert haben.
2. Nach einem gemeinsamen Abschnitt von $t$ Schritten hängt jeder Endwert von $z$ in der Form $a+3^p z$ ab. Um einen weiteren Start anzuschließen, gleichen wir zwei solche Ausdrücke auf einer Teilfolge an. Bei $q>p$ wählen wir das nächste Bit von $z$ so, dass die Seite mit Exponent $q$ gerade ist. Sind beide Seiten gerade, halbiert sich die positive Abweichung $|3^{q-p}a-b|$. Ist die andere Seite ungerade, schrumpft der Exponentenunterschied. Bei Abweichung null erzwingen wir zuerst einen gemeinsamen ungeraden Schritt, der eine von null verschiedene Abweichung erzeugt. Bei gleichen Exponenten verringern ein oder zwei Schritte den Abstand ab zwei. Abstand eins löst das Paar $8u+4,8u+5$ in drei verkürzten Schritten.
3. Der Vergleich der Parameter $z=0$ und $z=1$ zeigt, dass die Exponenten $p$ aller Bahnen übereinstimmen. Sie zählen die ungeraden Schritte. Also treffen sich alle Mitglieder auch nach derselben Zahl $t+p\le2t$ gewöhnlicher Schritte. Vor diesem Treffen kann bei $X>2^{2t}$ niemand die 1 erreicht haben, weil ein Start mit $C^i(y)=1$ höchstens $2^i$ sein kann. Daher überträgt sich ein Zeitlimit ohne Zusatzkosten auf den Block.
4. Der Satz aus Beitrag 2846796 liefert viele geeignete Startwerte in der Restklasse $r\bmod 2^t$ im engeren Intervall $[X,64X/63]$. Zwei solche Starts unterscheiden sich um mindestens $2^t>k$. Andernfalls würden die Parameter 0 und 1 trotz der positiven Steigung denselben Endwert liefern. Für $X\ge3906k$ passt auch das Ende jedes Blocks noch in $[X,63X/62]$.

## Nachprüfbares Beispiel

Für jedes ganze $z\ge0$ und $0\le i<16$ gilt

$$
C^{70}(226260646779268+2^{50}z+i)=700703579+3486784401z.
$$

Alle 16 Bahnen stehen nach 70 gewöhnlichen Schritten am selben Ort. Dabei ist weder eine erste Begegnung noch das Erreichen der 1 nach 70 Schritten behauptet. Der Beweis `Thin.block16` prüft die beiden Parameterwerte 0 und 1 im Lean-Kernel und nutzt dann die affine Formel für alle $z$.

## Einordnung und Reproduktion

Die Existenz beliebig langer Folgen gleicher Laufzeit ist bereits als [A078441 bei Left to Solve](https://lefttosolve.com/p/oeis-a078441) formalisiert. Siehe auch [OEIS A400985](https://oeis.org/A400985). Unser Schwerpunkt liegt auf der Verteilung hypothetischer Gegenbeispiele und dem endlichen Test. Ein Anspruch auf Erstbeweis wird nicht erhoben.

Die Projektbeiträge 2849907, 2849913, 2849917, 2849918 und 2849922 enthalten den Zusatz zur Vorarbeit. Die Datei CollatzRuns.lean schließt die Vorarbeit ein. Beitrag 2849956 ist das separate Beispiel. Die fünf Teile wurden nach dem Hochladen zurückgelesen, verglichen und erneut kompiliert. Der Prüfstand ist Lean 4.19.0 mit Std. Im Verzeichnis mit beiden Dateien genügen unter Linux folgende Befehle.

```bash
lean -o CollatzRuns.olean CollatzRuns.lean
LEAN_PATH=. lean CollatzRuns16.lean
```

Die Axiomprüfung der zentralen Sätze weist nur die Lean-Standardaxiome propext, Classical.choice und Quot.sound beziehungsweise Teilmengen davon aus. Es gibt keine Beweislücke in den genannten Teilsätzen. Ein vollständiger Beweis der [Projektaufgabe](https://lefttosolve.com/p/CollatzConjecture.collatz_conjecture) wurde nicht eingereicht.
