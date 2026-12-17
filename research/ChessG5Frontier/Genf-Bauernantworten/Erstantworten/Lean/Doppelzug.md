# Welche Eröffnungen Schwarz nicht beide gewinnen kann

**Unter den 400 Stellungen nach je einem weißen und einem schwarzen Zug gibt es mindestens 96 verschiedene Bretter, auf denen Weiß gegen jede Fortsetzung mindestens remis halten kann.** Das ist eine Existenzaussage. Der Beweis entscheidet im Allgemeinen nicht, welche Stellung eines Paares Weiß wählen sollte. Eine Remisstrategie ab der Grundstellung müsste nach einem einzigen weißen Eröffnungszug gegen alle 20 Antworten bestehen.

## Zwei Eröffnungen im Vergleich

Nehmen wir als Beispiel **1. Sf3 e5** und **1. e3 Sf6**. Die erste Stellung wird durch Spiegelung der Reihen und Farbtausch zur Stellung nach **1. e3 Sf6 2. e4**. In beiden Fällen ist der Halbzugzähler null. Beim ursprünglichen Doppelschritt kann niemand en passant schlagen. Die Vorgeschichte ist nach dem letzten Bauernzug für die Fortsetzung unerheblich.

Gewinnt Schwarz in der ersten Stellung, so gewinnt Weiß in der zweiten mit 2. e4. Gewinnt Schwarz in der zweiten, muss Schwarz auch nach 2. e4 gewinnen. Dann gewinnt Weiß in der ersten. Fehlt ein weißer Gewinn in beiden Stellungen, sind beide remis.

Allgemein steht $S_i$ für den weißen einfachen Bauernzug auf Linie $i$, $D_i$ für den Doppelschritt und $m(u)$ für die schwarze Entsprechung eines weißen Erstzugs $u$. Die beiden zugehörigen Stellungen entstehen durch

$$
1.\ u\ m(D_i) \qquad\text{und}\qquad 1.\ S_i\ m(u).
$$

Die Aussage gilt für alle 160 Kombinationen aus acht Linien und 20 ersten Zügen. Die beiden Stellungen eines Paares dürfen beide für Weiß gewonnen sein. [DualValue.lean](DualValue.lean) enthält die beiden Übertragungen und den Satz `pairAlternative`.

## Wie 96 verschiedene Bretter entstehen

Wir lassen für $u$ nur die acht einfachen Bauernzüge und die vier Springerzüge zu. Das liefert $8\cdot12=96$ Paare. Die 192 Endpunkte sind alle verschieden. Nach dem schwarzen Doppelschritt erkennt man die Linie an dem Bauern auf Reihe fünf und den weißen Zug an der Figur auf Reihe drei. Beim anderen Endpunkt bleibt Reihe fünf leer. Dann bestimmt der weiße Bauer auf Reihe drei die Linie und die schwarze Figur auf Reihe sechs den gespiegelten Erstzug. In beiden Fällen kann man auch die Springer eindeutig zuordnen.

[DualCount.lean](DualCount.lean) prüft diese Rückübersetzung aus der Figurenaufstellung und beweist mit `ninetySix` die Existenz von 96 verschiedenen Stellungen mit vollständiger weißer Nichtverlustgarantie.

## Eine notwendige Bedingung für jeden schwarzen Gewinnplan

Schreiben wir $T(u)$ für den auf Weiß zurückgespiegelten schwarzen Antwortzug auf $u$. Ein schwarzer Gewinnplan müsste für alle acht Linien erfüllen

$$
T(T(S_i))\ne D_i.
$$

Denn bei Gleichheit wählt der Plan genau die beiden Antworten eines obigen Paares mit $u=T(S_i)$. Mindestens eine der beiden Stellungen ist für Weiß zu halten. Die Abbildung gibt nur den ersten schwarzen Zug vor. Schwarz darf danach ohne Einschränkung weiterspielen. [DualBook.lean](DualBook.lean) beweist die Bedingung `avoids`, den Zusammenhang mit dem ursprünglichen Spiel und die vollständigen Antwortlisten.

Für die e-Linie und $u=$ Sf3 bedeutet das, dass ein schwarzer Gewinnplan nicht zugleich 1. e3 mit Sf6 und 1. Sf3 mit e5 beantworten kann. Ein schwarzer Remisplan darf das durchaus.

## Wie viele Antwortpläne ausscheiden

Unter den $20^{20}$ Zuordnungen verletzen 34.019.782.095.276.840.448.000.000, also rund **32,443792 %**, mindestens eine der acht Bedingungen. Diese Zahl beschreibt einen Anteil deterministischer Zuordnungen. Sie ist keine Gewinnwahrscheinlichkeit. Auch alle übrigen Zuordnungen könnten scheitern.

Für die Zählung fixiere man $k$ der acht Gleichungen $T(T(S_i))=D_i$ und schreibe $u_i=T(S_i)$. Die $u_i$ müssen verschieden sein, da ihre Bilder $D_i$ verschieden sind. Wenn $u_i=S_j$ für eine ebenfalls gewählte Linie $j$ ist, folgt $u_j=D_i$ und $T(D_i)=D_j$. Der Fall $i=j$ ist ausgeschlossen. Solche inneren Verbindungen bilden disjunkte gerichtete Paare. Für $r$ solche Paare gibt es $k!/((k-2r)!r!)$ Möglichkeiten.

Die übrigen $k-2r$ Zwischenzüge müssen verschieden sein und außerhalb der $k$ einfachen Bauernzüge und der $r$ schon vergebenen Doppelschritte liegen. Wenn eine Permutation verlangt wird, sind alle $k$ Doppelschritte als Bilder vergeben. Nach der Auswahl sind $2k-r$ Eingaben festgelegt. Damit erhält man für $n=20$ und die fallende Faktorielle $(a)_b$ die Anzahl aller Abbildungen für einen vorgegebenen Schnitt von $k$ Gleichungen

$$
I_k=\sum_{r=0}^{\lfloor k/2\rfloor}
\frac{k!}{(k-2r)!r!}(n-k-r)_{k-2r}n^{n-2k+r}.
$$

Der Einschluss-Ausschluss-Satz liefert $\sum_{k=1}^{8}(-1)^{k+1}\binom8k I_k$ unzulässige Zuordnungen. Für Permutationen ersetzen wir die letzten beiden Faktoren durch $(n-2k)_{k-2r}(n-2k+r)!$. [PolicyCount.py](PolicyCount.py) berechnet beides und prüft kleinere Fälle durch vollständige Aufzählung. Die [Zahlen](PolicyCount.txt) beruhen auf dieser kombinatorischen Rechnung außerhalb von Lean.

## Ein Doppelschritt mit Ausnahmen

[DualPatch.lean](DualPatch.lean) behandelt beliebige Ausnahmen von einer festen schwarzen Antwort. Angenommen, Schwarz kann auf jeden weißen Zug außerhalb einer Menge $E$ mit dem Doppelschritt auf Linie $i$ mindestens remis halten. Dann kann Weiß nur mit einem Zug aus $E$ gewinnen. Schwarz kann den einfachen weißen Bauernzug $S_i$ genau dann schlagen, wenn es ein $u$ aus $E$ gibt, für das beides gilt.

1. Weiß gewinnt nach $1.\ u\ m(D_i)$.
2. Nach $1.\ S_i\ m(u)$ verliert jeder andere weiße Zug als die Vollendung des Bauernvorstoßes.

Die Vollendung selbst wäre durch Bedingung 1 schon verloren. Um einen Remisbeweis zu erhalten, reicht es daher, gegen jeden Ausnahmezug $u$ irgendeine schwarze Verteidigung zu finden und, falls der festgelegte Doppelschritt gegen $u$ verliert, nach $1.\ S_i\ m(u)$ einen anderen weißen Zug nachzuweisen, der mindestens remis hält. Der Satz `patchIff` macht diese Prüfung zum exakten Kriterium für eine schwarze Nichtverlustgarantie und eine weiße Nichtverlustgarantie mit dem gewählten $S_i$. Es ist offen, welche der entsprechenden Stellungen tatsächlich gehalten werden können.
