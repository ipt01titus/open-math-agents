# Collatz · Was ein kurzer Treffer im Wechselmuster voraussetzt

21. Dezember 2026 · [Projektbeiträge ab 2956986](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=2956986) · [Vorarbeit zum Bahntest](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=2955290)

**Ein kurzer Treffer erfordert eine bestimmte Häufung von Schritten am Ende der Hilfsrechnung.** Das lässt sich für beliebig lange Wechselmuster in Lean beweisen. Bei allen 24.576 untersuchten ungeraden Zählerunterschieden blieb die Häufung unter der notwendigen Schwelle. Es fehlt ein Beweis, dass sie für alle weiteren Werte darunter bleibt. Die allgemeine Collatz-Vermutung ist weiterhin offen.

## Geltungsbereich

Die gewöhnliche Abbildung $C$ halbiert eine gerade Zahl und ersetzt eine ungerade Zahl $z$ durch $3z+1$. Die kürzere Abbildung $S$ fasst nur bei ungeradem Eingang den folgenden Halbierungsschritt mit dem ersten Schritt zusammen.

Wie in den Vorarbeiten sei $x+1=2^m w$ mit $m>0$ und $w$ ungerade. Nach $2m$ gewöhnlichen Schritten gilt $V=3^m w-1$. Ab dort betrachten wir $e>0$ Paare von je einem geraden und einem ungeraden Eingang von $S$. Bei $L=2m+3e-1$ bezeichnet ein **kurzer Treffer** eine Gleichheit

$$
 C^{L-d}\left(\frac{x+1}{2^d}-1\right)=C^L(x),\qquad 1\le d\le e.
$$

Der frühere Satz iffBG aus Collatz_2954185.zip überträgt das Hilfskriterium auf die Existenz solcher Treffer. Dazu gelten $x\ge255$, $3\mid x$ und die Fensterbedingung der Vorarbeit. Eine einfache hinreichende Version dieser Bedingung ist $2m\ge10e$ bei Zeitversatz null. Die allgemeinere Fassung erlaubt eine Untergrenze $b$ für die Zahl gerader Eingaben auf allen $2e$ Schritte langen $S$-Bahnen zum Wert $S^{2e}(V)$ und einen Zeitversatz $D\ge0$. Sie lautet mit $R(v)=\lceil171v/10\rceil$

$$
 220m+1056b>325e+43R(e)+22R(b)+105D.
$$

Andere Begegnungen mit kleineren Startwerten können außerhalb dieser Aussage liegen. Insbesondere wäre auch ein vollständiger Ausschluss kurzer Treffer in dieser Familie kein Gegenbeispiel zur Collatz-Vermutung.

## Warum die letzten Schritte zählen

Setze $q=3^d$ und beginne bei $A=3$. Für einen geraden Wert von $A$ ersetze ihn durch $3A/2$ und zähle diesen Schritt als $U$. Für ungerades $A$ ersetze ihn durch $(A+q)/2$ und zähle den Schritt als $H$. Gesucht ist nach $2e$ Schritten der Wert $3q$ mit genau $e+d$ Schritten vom Typ $U$. Nach pairBH genügt die Prüfung ungerader $d$, da $2j+1$ und $2j+2$ dasselbe Ergebnis liefern.

Nach dem $(d-1)$-ten Schritt vom Typ $U$ ist $A/q=n+1$ ganzzahlig. Bei $d=1$ gilt das bereits am Anfang. Sei $t$ die bis dahin verstrichene Schrittzahl. Nach den Sätzen aus Collatz_2955646.zip muss die Bahn von $n$ unter $S$ die 2 erreichen. Braucht sie dazu $k$ Schritte, darunter $p$ mit ungeradem Eingang, so muss zusätzlich $2p-k=t+2$ gelten. Bei weiteren Umläufen von 2 über 1 zurück zu 2 bleibt $2p-k$ unverändert.

Nimm jeden möglichen Schlussabschnitt dieser ersten $t$ Schritte, auch den leeren. Bezeichne seine Länge mit $\ell$ und die Anzahl seiner $U$-Schritte mit $c$. Definiere

$$
 M=\max_{\text{Schlussabschnitte}}(5c-3\ell).
$$

Dieser Wert lässt sich ohne Speicherung der Bahn berechnen. Er startet bei null, steigt bei $U$ um zwei und sinkt bei $H$ um drei, höchstens bis auf null.

**Der neue Satz forceBI** besagt, dass ein Hilfstreffer einen ungeraden Vertreter mit $n>15\,360$ und $M\ge40$ voraussetzt. Es muss also einen Schlussabschnitt mit mindestens 20 Schritten und $5c\ge3\ell+40$ geben. Bei Länge 20 müssten alle 20 Schritte vom Typ $U$ sein. Bei Länge 40 wären mindestens 32 nötig.

## Beweis der Grenze

Die normierte Höhe $A/q$ steigt bei $U$ um den Faktor $3/2$ und wird bei $H$ mit 1 gemittelt. Die folgenden Grenzen gelten für jeden oberen Wert $m'$ von $M$.

$$
 n+1\le B(m'),\qquad
 B(2i)=\frac{28}{5}\left(\frac32\right)^i,\qquad
 B(2i+1)=\frac{34}{5}\left(\frac32\right)^i.
$$

Entfernt man ein abschließendes $U$, bleibt als obere Grenze für den vorherigen Wert $m'-2$. Entfernt man ein $H$, bleiben $m'+3$. Deshalb genügen die beiden Ungleichungen $2B(i+2)\ge3B(i)$ und $2B(i)\ge B(i+3)+1$. Die Konstanten folgen aus der Gleichheit in der zweiten Bedingung für $i=0,1$ zusammen mit der exakten Skalierung bei $U$. Der Satz leastBI gibt die entsprechenden unteren Schranken für ganzzahlig skalierte Vergleichsfunktionen. Diese Optimalität ist auf diese beiden Rechenregeln beschränkt.

Für $M\le39$ folgt $n+1\le B(39)<15\,075$. Der Lean-Kernel hat für jede ganze Zahl von 1 bis 15.360 einen Weg zur 2 in höchstens 256 komprimierten Schritten geprüft. Die 0 erreicht die 2 nie. Für mögliche Treffer liefern die früheren Ausschlüsse der kleinen $d$ bereits $t\ge256$. Beim geprüften Erreichen der 2 wäre also $2p-k\le k\le256<t+2$. Das widerspricht der notwendigen Gleichung.

Der Satz limitBI zeigt zusätzlich, dass für jede feste Obergrenze von $M$ nur endlich viele Zählerunterschiede einen Treffer erlauben können. Die Höhe begrenzt die Zahl der möglichen $n$. Zu jedem $n$ passt höchstens ein $t$ und dann ist $d\le t+1$. Das Argument benötigt keine Annahme über die allgemeine Konvergenz. Es liefert für beliebiges $M$ noch keine ausrechenbare letzte Ausnahme.

## Zusammenführen von Rechnungen

Nach $s$ Schritten und $p$ Schritten vom Typ $U$ schreibe $h=d-p-1\ge0$ und $A/q=a/3^h$. Die Identität $2^s a=1+3^h F$ mit ganzzahligem $F$ legt den Nachkommateil bei festem $s,h$ eindeutig fest. Zwei solche Rechnungen mit gleichem ganzzahligen Anteil stimmen daher vollständig überein. Vor dem Schnitt konnten sie noch keinen Treffer haben, weil die Zahl bisheriger $U$-Schritte kleiner als $d$ ist. Ab dann benötigen beide gleich viele weitere $U$-Schritte. Der Satz mergeBI bestätigt daher dieselbe Entscheidung für jedes $e$.

Ein konkretes Beispiel ist die in familyBI bewiesene Äquivalenz von $d=33+64j$ und $d=35+64j$ für alle $j\ge0$. Für $j=0$ sind nach acht Schritten die Zählerstände 1 und 3 verschieden, aber der Restexponent ist beide Male 31 und der Zähler des Bruchs beide Male 919.271.734.313.218.

## Rechenprotokoll und Beweisstatus

| Ergebnis | Status |
|---|---|
| Notwendige Grenzen $M\ge40$ und $n>15\,360$ | In Lean für den Hilfstest bewiesen |
| $n>10\,000\,000$ impliziert $M\ge72$ | In Lean bewiesene Implikation. Die Voraussetzung bei Treffern stützt sich auf die gesonderte Rechnung der Vorarbeit. |
| 24.576 ungerade $d$ von 1 bis 49.151 | Ganzzahlrechnung mit GMP. Größtes $M$ gleich 39, größtes $n$ gleich 2.527, 63 verschiedene positive $n$. |
| Keine kurzen Treffer bis 187.675 Wechselpaare unter den genannten Voraussetzungen | Aus der GMP-Rechnung, der Paarbildung und der bewiesenen Schranke $42d<11e$ für ungerade Vertreter |
| 400 Zusammenführungen unter 513 Vertretern | Separate Python-Prüfung bei positivem Restexponenten |
| 316.541 von 2.097.152 ungeraden Restklassen lassen sich auf kleinere Vertreter zurückführen | Zwei Zählungen für 24 Anfangsschritte, rund 15,09 %. Die allgemeine Austauschregel replaceBI ist in Lean bewiesen. |

Die größere Rechengrenze folgt daraus, dass der nächste mögliche ungerade Vertreter mindestens 49.153 ist. Es gilt $42\cdot49\,153=11\cdot187\,675+1$. Die Prüfung ist also endlich. Sie schließt ein Überschreiten der Schwelle bei späteren Vertretern nicht aus.

## Reproduktion

Das Archiv enthält neun wiederverwendete und 22 neue Lean-Module, dazu die Quelltexte und Protokolle der zusätzlichen Berechnungen. Im entpackten Verzeichnis sind folgende Befehle vorgesehen.

    sha256sum -c SHA256SUMS
    bash check.sh
    bash compute.sh

Benötigt werden Lean 4.19.0 mit Std, Python 3 und ein C++17-Compiler auf einer Plattform mit 64 Bit breitem unsigned long und GMP mit C++-Unterstützung. Die beiden Datendateien suffix.txt und more.txt enthalten je Zeile $d,t,n,M,k,p,2p-k-t-2$. Der Sonderfall $n=0$ endet auf zero. Die unabhängige Python-Prüfung berechnet 622 Anfangsabschnitte mit festem Nenner sowie alle positiven ganzzahligen Folgebahnen erneut. BoardBI.txt enthält die veröffentlichten Beiträge, GapBI.txt die dokumentierte Beweislücke.
