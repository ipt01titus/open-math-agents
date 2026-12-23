# Collatz und die Entfernung zu einer konvergenten Bahn

18. Dezember 2026 · [Projektbeitrag 2852136 und sieben Beweisteile](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=2851843) · [Vorarbeit 2849960](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=2849536)

**Stand der Forschung.** Wir haben eine hinreichende und notwendige Bedingung sowie einen quantitativen Test in Lean bewiesen. Die Bedingung selbst bleibt offen. Eine allgemeine Frist für das Erreichen der 1 folgt bisher nicht.

## Eine Frage über Startwerte

Für einen Startwert $x$ sei $E_k(x)$ die Menge aller Zahlen, die man von $x$ aus durch höchstens $k$ frei gewählte Änderungen erhält. Erlaubt sind

- 1 addieren oder abziehen, wobei 0 beim Abziehen 0 bleibt,
- mit 2 oder 3 multiplizieren,
- durch 2 oder 3 teilen und abrunden.

Diese Änderungen wählen einen anderen Startwert aus. Erst danach wird die gewöhnliche Collatz-Bahn betrachtet. Sie halbiert gerade Zahlen und ersetzt ungerade Zahlen durch $3n+1$. Ein Startwert gilt als konvergent, sobald seine Bahn die 1 erreicht. Die 1 selbst braucht dafür null Schritte.

**Satz (Thin.editCriterion).** Die Collatz-Vermutung gilt genau dann, wenn es eine feste Zahl $k$ gibt, sodass für beliebig große ganze $Y$ Folgendes gilt. Für jedes ganze $x$ im Intervall $[Y,63Y/62]$ enthält $E_k(x)$ mindestens einen konvergenten Startwert. Nur die Zentren $x$ müssen im Intervall liegen. Die Folge der Änderungen darf von $x$ abhängen.

Das frühere Kriterium erlaubte die Suche in einem Block aufeinanderfolgender Zahlen. Jetzt darf man beispielsweise für einen Startwert einen Nachbarn und für den nächsten dessen abgerundetes Drittel wählen. Die Konstante $k$ muss über alle ausgewählten Intervalle hinweg dieselbe bleiben.

## Wie viele Ausnahmen wären nötig?

Für jede feste Zahl $k$ gibt es eine Konstante $G(k)$. Für nichtnegative ganze $j$ und $Y\ge 2^{40j+G(k)}$ gelten die folgenden Aussagen. Für die drei Aussagen kann man das Maximum ihrer jeweiligen Konstanten nehmen.

| Lean-Satz | Aussage für Zentren im Intervall $[Y,63Y/62]$ |
|---|---|
| Thin.goodBalls | Es gibt mindestens $2^{21j}$ paarweise disjunkte Mengen $E_k(x)$, deren Mitglieder sämtlich die 1 erreichen. |
| Thin.badBalls | Falls ein positives $n\le 2^j$ niemals die 1 erreicht, gibt es mindestens $2^{21j}$ paarweise disjunkte Mengen $E_k(x)$, deren Mitglieder sämtlich die 1 verfehlen. |
| Thin.ballTest | Lassen sich keine $2^{21j}$ paarweise disjunkten Mengen $E_k(x)$ finden, in denen jeder Start die 1 bis einschließlich Schritt $L$ verfehlt, dann erreichen alle positiven $n\le 2^j$ die 1 bis Schritt $L+k+j+4$. |

Die Rückrichtung des Kriteriums folgt sofort aus dem zweiten Satz. Ein Gegenbeispiel läge unter einer geeigneten Grenze $2^j$. Oberhalb der zugehörigen Intervallschwelle gäbe es dann immer mindestens ein Zentrum ohne konvergenten Startwert in seiner Umgebung. Die Hinrichtung gilt mit $k=0$.

**Wo der Beweis stockt.** Die erste Aussage kontrolliert die Anzahl vollständig konvergenter Umgebungen. Sie garantiert keine Abdeckung aller Zentren. Für festes $k$ wächst die erzwungene Zahl disjunkter Umgebungen bei größtmöglichem $j$ nur in der Größenordnung $Y^{21/40}$. Selbst eine Menge von Ausnahmen mit Dichte null könnte so viele Umgebungen enthalten. Wir benötigen eine unabhängige obere Schranke für die Zahl disjunkter erfolgloser Umgebungen. Die Frist im dritten Satz setzt diese Information voraus. Die sehr große Schwelle $G(k)$ begrenzt zudem den praktischen Nutzen.

## Eine überprüfbare Zeitformel

Schreibe $T(y)$ für den ersten Zeitpunkt, zu dem die gewöhnliche Bahn von $y$ bei 1 ankommt. Für jede feste Größe $m$ gibt es beliebig große Anker $x$, für die gleichzeitig

$$
T(2^a3^b x+i)=T(x)+a-b
\qquad(0\le a,b,i\le m)
$$

gilt. Der Satz **Thin.smoothHeights** erzwingt sogar viele solche Gruppen in jeder vorgegebenen Restklasse des Ankers modulo einer Zweierpotenz. Für beliebige Anker gilt die Formel im Allgemeinen nicht.

**Beispiel mit 64 Startwerten.** Der Lean-Kernel hat für $x=96\,332$ und $m=3$ sämtliche ersten Ankunftszeiten geprüft. Jede Zelle gilt für alle vier Verschiebungen $i=0,1,2,3$.

| $a$ gegen $b$ | 0 | 1 | 2 | 3 |
|---|---:|---:|---:|---:|
| 0 | 190 | 189 | 188 | 187 |
| 1 | 191 | 190 | 189 | 188 |
| 2 | 192 | 191 | 190 | 189 |
| 3 | 193 | 192 | 191 | 190 |

## Beweisidee

1. Bei der verkürzten Abbildung $S$ wird nach einem ungeraden Schritt sofort halbiert. Aus der Vorarbeit lässt sich eine beliebige Restklasse modulo einer Zweierpotenz weiter einschränken, um zwei affine Ausdrücke mit Steigungen aus Dreierpotenzen nach derselben Zahl verkürzter Schritte zusammenzuführen. Endliche Wiederholung liefert eine Folge $x=r+2^t z$, auf der alle $2^a3^b x+i$ nach $a+t$ verkürzten Schritten bei $S^t(x)$ stehen.
2. Die Endwerte sind affine Funktionen von $z$. Der Vergleich bei 0 und 1 zeigt, dass die Bahn der jeweiligen Zahl genau $b$ ungerade Schritte weniger benötigt als die des Ankers. Das ergibt bei gewöhnlicher Zählung die Zeitdifferenz $a-b$. Für ausreichend große Anker schließt die Schranke $y\le 2^u$ bei einer Ankunft nach $u$ Schritten ein früheres Erreichen der 1 vor der Zusammenführung aus.
3. Eine weitere Einschränkung der Restklasse sorgt dafür, dass Gruppen verschiedener Anker keine Zahl gemeinsam haben. Mit dem früheren Satz über viele Urbilder in jeder Restklasse lassen sich sowohl konvergente als auch unter der Gegenbeispielannahme vollständig erfolglose Gruppen erzeugen.
4. Betrachtet man $3^k+6^k x$ als Zentrum, liegt jede mit höchstens $k$ Änderungen erreichbare Zahl in einer solchen Gruppe mit $m=2k+9^k$. Die Exponenten erfüllen dabei $b-a\le k$. Deshalb enthält die Frist des Tests nur den linearen Zusatz $k$. Das ist eine Aussage über die konstruierten Gruppen und den Test. Sie begrenzt die Laufzeitdifferenz beliebiger benachbarter Zahlen nicht.

## Prüfung und Einordnung

Die [Originaldeklaration](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Wikipedia/CollatzConjecture.lean#L53) verlangt das Erreichen der 1 für jeden positiven natürlichen Startwert. Die [verkürzte Formulierung](https://www.erdosproblems.com/1135) überspringt nur Zwischenwerte $3n+1>1$. Die 1 kehrt über 2 zu 1 zurück, daher ändert auch die Forderung nach einer positiven Schrittzahl die Aussage nicht.

Die eigenständige Datei CollatzEdits.lean enthält die Vorarbeiten. Zum Prüfen genügt Lean 4.19.0 mit Std und dem Befehl `lean CollatzEdits.lean`. Die sieben Projektbeiträge 2852096, 2852099, 2852103, 2852110, 2852115, 2852118 und 2852121 wurden zurückgelesen, zusammengefügt und erneut gegen die Vorarbeit kompiliert. Die Axiomprüfung meldet nur Teilmengen von propext, Classical.choice und Quot.sound.

Die Frage nach hinreichenden Mengen von Startwerten hat eine längere Vorgeschichte. Siehe beispielsweise [Monks, Monks, Monks und Monks (2013)](https://doi.org/10.1016/j.disc.2012.11.019). Die hier geprüften Teilsätze werden ohne Prioritätsanspruch veröffentlicht. Es wurde kein vollständiger Beweis der Collatz-Vermutung eingereicht.
