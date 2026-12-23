# Collatz · Ein exaktes Kriterium für Begegnungen im ersten Anstieg

20. Dezember 2026 · [Projektbeiträge ab Nr. 2941434](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=2941059) · [Frühere Grenze für den Zeitversatz](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=2936636) · [Frühere Vergleichswerte](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=2932815)

## Ergebnis und Reichweite

Für die gewöhnliche Collatz-Abbildung $C$ zählt jede Halbierung als ein Schritt. Eine ungerade Eingabe wird in einem Schritt durch ihr Dreifaches plus eins ersetzt. Wir betrachten positive Startwerte $x$ mit

$$3^k\mid x,\qquad 2^m\mid x+1,\qquad k\ge1,\quad m\ge R\ge1.$$

Weitere Zweier- und Dreierfaktoren sind erlaubt. Am Zielindex $i=2R-1$ suchen wir einen kleineren positiven Start $y$ und einen Zeitversatz $L$ mit

$$C^{i+L}(y)=C^i(x).$$

Der frühere Satz Thin.delayAV stellt sicher, dass der Partner hier mehr Schritte benötigt. Bei einem geraden Zielindex $2R<2m$ ist die Begegnung äquivalent zu derjenigen bei $2R-1$ mit demselben Versatz. Das Ziel $C^{2R}(x)$ ist dann ungerade und hat nur die Verdopplung als Vorgänger. Bei $i=0$ ist ein kleinerer Partner wegen $3\mid x$ ausgeschlossen.

**Hauptsatz.** Für feste $k,R$ ist der kleinste über die ganze Klasse erreichbare Zeitversatz $L_*(k,R)$ höchstens $5k+10$. Dieser Mindestwert wird für jedes $m\ge R$ von beliebig großen Startwerten erreicht. Für jedes einzelne $x$ gibt es **höchstens einen** kleineren positiven Partner $y$, der den Klassenbestwert am gewählten Ziel erreicht.

Für ein bestimmtes $x$ kann dieser beste Zeitversatz vollständig ausfallen. Die obere Schranke gilt für den Klassenbestwert. Die Frage, ob jeder Start irgendwann auf eine kleinere Bahn trifft, bleibt offen.

## Das Kriterium mit zwei Rechenregeln

Der verkürzte positive Schritt $F$ und die Hilfsabbildung $G$ sind bei geraden Zahlen die Halbierung. Bei ungeraden Zahlen wird vor der Halbierung zum Dreifachen einmal 1 addiert und einmal 1 subtrahiert.

$$F(z)=(3z+1)/2,\qquad G(z)=(3z-1)/2.$$

Sei $a_p(v)$ die Zahl ungerader Eingaben in den ersten $p$ Schritten von $F$ ab $v$. Ein Zertifikat für $k,R$ entsteht folgendermaßen.

1. Wähle $p\ge0$ und $v\ge1$. Berechne $z=F^p(v)$ sowie $q=a_p(v)-k$. Erforderlich ist $q\ge1$.
2. Bilde $w=3^q-z$. Erforderlich ist $1\le w\le2^q$.
3. Starte $G$ bei $w$. Nach genau $q$ geraden und $R-q$ ungeraden Eingaben muss der Wert 1 sein. Da $G(1)=1$, lässt sich ein früheres Erreichen durch weitere ungerade Schritte ergänzen.
4. Wähle $s\ge0$ mit $2^{p+s}<3^{k+s}$. Für den günstigsten Versatz genügt das kleinste solche $s$.

Dann ist

$$\boxed{L_*(k,R)=\min (p+k+2s)}$$

über alle diese Zertifikate. Für feste $p,v$ ist bereits $q$ eindeutig, denn $3^{q-1}\le z<3^q$. Die Untergrenze folgt aus $3^q-2^q\ge3^{q-1}$. Die Klassensuche ist endlich. Es gibt ein Zertifikat mit Kosten $5k+10$, also genügt $p\le4k+10$. Ferner gilt $3^k v<2^p$. Der Test mit $G$ benötigt keine Vermutung über die Konvergenz dieser zweiten Abbildung.

**Für einen festen Start und einen festen Partner** liefert Thin.exactBA eine genauere Aussage. Schreibe $T=x/3^k$. Eine Begegnung mit vorgegebenem $L$ liegt genau dann vor, wenn ein Zertifikat und eine natürliche Zahl $n$ existieren mit

$$L=p+k+n,\qquad n\ge2s,\qquad C^n(y)=2^p T+v.$$

Im Grenzfall $n=2s$ gilt zusätzlich die folgende Gleichung. Für $L=L_*(k,R)$ ist dieser Grenzfall zwingend und die Gleichung zusammen mit einem optimalen Zertifikat notwendig und hinreichend.

$$\boxed{2^s(2^p T+v+1)=3^s(y+1).}$$

## Warum die zweite Bahn entsteht

### Vom Treffer zum Zertifikat

Setze $V_j=C^{2j}(x)=(3/2)^j(x+1)-1$ für $0\le j\le m$. Hänge an die Begegnung bei $2R-1$ die Halbierung auf $V_R$ an. Der Rückweg zum Partner besteht aus Verdopplungen mit Kosten 1 und ganzzahligen Schritten $z\mapsto(2z-1)/3$ mit Kosten 2.

Nach $d$ Verdopplungen und $R-j$ Rückwärtsdivisionen ist der Wert $2^d V_j+c$ mit $0\le c<2^d$. Bei einer Verdopplung wird $c$ verdoppelt, bei einer Rückwärtsdivision durch $c'$ mit $3c'+1=2c+2^d$ ersetzt. Solange $j>0$, ist der Wert mindestens $x$. Bei $j=0$ ist er $2^d x+c$.

Betrachte den Abstand $b=2^d-c$. Die Verdopplung verdoppelt auch $b$. Bei der anderen Operation erfüllt der neue Abstand $b'$ die Gleichung $3b'=2b+1$. Also ist $G(b')=b$. Rückwärts gelesen liegt damit eine Bahn von $G$ ab $2^d-c$ bis 1 mit $d$ geraden und $R$ ungeraden Eingaben vor.

Die ersten $d$ Schritte ab $c$ unter $F$ und ab $2^d-c$ unter $G$ haben jeweils dieselbe Eingabeparität. Die Summe ist bis zum letzten dieser Schritte gerade. Sie wird bei gerader Eingabe halbiert und bei ungerader Eingabe mit $3/2$ multipliziert. Haben diese Schritte $q$ ungerade Eingaben, so ist ihre Endsumme $3^q$. Auf der zweiten Bahn bleiben $q$ gerade und $R-q$ ungerade Eingaben bis 1. Das ist Thin.peelBA.

Im weiteren Rückweg von $2^d x+c$ trennen wir wie in der Vorarbeit die $k$ Dreierfaktoren ab. Nach $h$ weiteren verkürzten Rückwärtsschritten mit $u\le k$ Divisionen steht $2^{d+h}3^{k-u}T+v$. Der Rest erfüllt $F^h(v)=c$ und $a_h(v)=u$. Für $u>0$ gilt $v>0$ und $3^u v\le2^h c<2^{d+h}$. Der Hauptterm ist daher bis einschließlich $u=k$ mindestens $x$. Bei $u=0$ gilt das unmittelbar.

Am Schnitt vor der nächsten Division gilt $u=k$ und $p=d+h$. Wir erhalten $z=F^p(v)=F^d(c)$ und $a_p(v)=k+q$. Der Partner gelangt in $n=L-p-k$ gewöhnlichen Schritten zu $2^p T+v$. Sind darunter $s$ ungerade verkürzte Schritte, so ist $2s\le n$. Der um eins erhöhte Wert wächst dabei je ungeradem Schritt um den Faktor $3/2$ und bei geradem Schritt höchstens um den Faktor 1. Aus $y+1\le x$ folgt $2^{p+s}<3^{k+s}$. Bei $n=2s$ gab es nur ungerade verkürzte Schritte und die angegebene Gleichung folgt exakt.

### Vom Zertifikat zum Treffer

Die ersten $p$ Paritäten von $v+2^p T$ stimmen mit denen von $v$ überein. Nach $p$ verkürzten Schritten steht dort

$$F^p(v)+3^{k+q}T=3^q(x+1)-w.$$

Dieser Wert und $w$ haben die durch $2^R$ teilbare Summe $3^q(x+1)$. Führe für weitere $R$ Schritte gleichzeitig $F$ auf der ersten und $G$ auf der zweiten Zahl aus. Die Paritäten stimmen bis zum Ende überein. Die zweite Zahl erreicht 1, und die erste erreicht $V_R$. Während des letzten verkürzten Schritts wird als letzte gewöhnliche Operation halbiert. Daher steht einen Schritt früher genau $2V_R=C^{2R-1}(x)$. Die gewöhnlichen Schritte ab $2^p T+v$ bis dorthin zählen $2R-1+p+k$.

Für die Konstruktion wählt man $T$ groß genug mit

$$3^kT\equiv-1\pmod{2^m},\qquad 2^p T\equiv-v-1\pmod{3^s}.$$

Die beiden Restbedingungen sind vereinbar. Für $T>2^s(v+1)$ ist $y=2^s(2^p T+v+1)/3^s-1$ positiv und kleiner als $x=3^kT$. Die ersten $2s$ gewöhnlichen Schritte ab $y$ führen zum Schnittwert. Somit wird der zertifizierte Versatz erreicht. Für die universelle Schranke genügen $p=2(k+1)$, $v=1$, $q=1$, $w=2$, $s=k+4$. Die Bahn von $G$ geht von 2 nach 1 und bleibt dort. Der Vergleich $2^{3k+6}<3^{2k+4}$ gilt für jedes $k\ge1$.

### Warum der Partner eindeutig ist

Alle optimalen Zertifikate für feste $k,R$ haben dasselbe $p$ und dasselbe $s$. Hätte eines ein kleineres $p$, könnte es mit dem $s$ des anderen kombiniert werden. Es bliebe zulässig und hätte geringere Kosten. Außerdem folgt aus $3^k v<2^p$ und $2^{p+s}<3^{k+s}$ die strikte Schranke $0<2^s v<3^s$. Zwei verschiedene Partner müssten sich in der rechten Seite der Gleichung um mindestens $3^s$ unterscheiden. Links ist der mögliche Unterschied kleiner als $3^s$. Damit ist der Partner eindeutig.

## Welche Starts erreichen den Klassenbestwert?

Im Folgenden ist die relative Dichte der Anteil unter den positiven $x\le X$ mit $3^k\mid x$ und $2^m\mid x+1$ im Grenzwert $X\to\infty$. Jedes optimale $v$ beschreibt bis auf endlich viele kleine Werte genau eine Restklasse von $T$ modulo $3^s$. Verschiedene $v$ ergeben verschiedene Restklassen, da $0<v<3^s$. Der zusätzliche Faktor $2^m$ beeinflusst ihre relative Häufigkeit nicht. Für feste $k,m,R$ beträgt die Dichte somit

$$\frac{\#\{\text{optimale }v\}}{3^s}<2^{-s}.$$

### Gemeinsame Schranke für alle Ziele im ersten Anstieg

Für $k\ge42$ ist der Anteil der Starts, die an mindestens einem der Ziele $1\le i<2m$ den jeweils besten Zeitversatz ihrer Klasse erreichen, **kleiner als $1/4096$**. Hier sind $k$ und $m$ fest, und die Schranke ist von $m$ unabhängig. Auch längere Anstiege bei einzelnen Klassenmitgliedern sind möglich. Die Aussage endet beim Index $2m-1$.

Aus der früheren Grenze Thin.lastAY folgt $2^L>6^k2^{32}$. Zugleich ergibt die Zertifikatsbedingung $2^L<6^{k+s}$. Da $6^{12}<2^{32}$, ist $s\ge13$. Für ein solches $s$ kann über alle Zielpositionen hinweg nur ein einziges optimales $p$ vorkommen. Gäbe es ein größeres zulässiges $p'$ bei demselben $s$, so wäre bereits $2^{p+s+1}<3^{k+s}$. Dann wäre $2^{p+s-1}<3^{k+s-1}$, was die Kosten des ersten Zertifikats um zwei senken würde. Die beiden Schritte sind als Thin.floorBA und Thin.samePowerBA geprüft.

Für festes $s$ gilt daher dieselbe Schranke $2^{-s}$ für die Vereinigung der Restklassen aller Zielpositionen mit diesem $s$. Es gibt nur endlich viele Ziele. Die Summe über $s\ge13$ ist $2^{-12}=1/4096$. Diese Dichteableitung ist außerhalb von Lean formuliert. Sie beschränkt nur das Erreichen des Klassenbestwerts. Spätere Treffer sind dadurch nicht ausgeschlossen.

## Rechnung für die Exponenten 1 bis 100

Die Suche über $F$ und $G$ und eine zweite Suche über die ursprüngliche Rückwärtsrechnung liefern dieselben 309 relevanten Hilfsstarts, gezählt als Zeilen mit ihrem jeweiligen $k$. Sie bestätigen sämtliche 300 früheren Mindestwerte. Insgesamt enthält die Dichtetabelle 193 ausgewertete Zielpositionen. Für jedes $k$ bleibt die letzte angegebene Zeile auch für alle größeren $R$ gültig, sofern $m\ge R$ ist.

| $k$ | $R$ | Ziel $i$ | Kleinster Versatz | Relativer Anteil |
|---:|---:|---:|---:|---:|
| 38 | 1 | 1 | 129 | $1/531441$ |
| 38 | 2 | 3 | 124 | $1/59049$ |
| 53 | 1 | 1 | 186 | $1/3^{19}$ |
| 53 | 2 | 3 | 186 | $3/3^{19}$ |
| 53 | 3 | 5 | 183 | $1/3^{18}$ |
| 57 | 1 | 1 | 204 | $11/3^{22}$ |
| 100 | 1 | 1 | 328 | $1/3^{27}$ |
| 100 | 2 | 3 | 328 | $2/3^{27}$ |

Bei $k=53$ bleibt der Mindestversatz vom ersten bis zum dritten Zielschritt unverändert. Zugleich verdreifacht sich der Anteil der Starts, die ihn erreichen. Beim fünften Schritt verkürzt sich der Mindestversatz um drei.

Zur Vollständigkeit der Rechnung findet die erste Suche für jedes $k$ bereits bei $R=1$ einen Kandidaten mit $p\le \lfloor k\log_2 3\rfloor+17$. Dieser bleibt für jedes größere $R$ durch Warten bei 1 gültig. Ein größeres $p$ kann die Kosten nicht senken oder gleichziehen, da das kleinste zulässige $s$ mit $p$ nicht abnimmt. Die Schranke $v<2^p/3^k$ rechtfertigt damit die endliche Suche über $v<2^{17}$. Die zweite Suche verwendet nur die erreichten Grenzen für $p$ und prüft unabhängig alle dafür zulässigen Hilfsstarts über den ursprünglichen Rest $c$. Für jede der 309 Zeilen wurde das zugehörige Beispiel direkt mit $C$ geprüft.

## Archiv und Reproduktion

Die neun öffentlichen Codebeiträge enthalten elf neue Lean-Module. Zusammenfassung und abschließende Notiz sind ebenfalls im Archiv enthalten. Das Zusatzmodul CollatzFraction.lean und die gemeinsame Schranke über alle Zielpositionen kamen danach im Archiv hinzu. Der vollständige Prüflauf umfasst 37 Lean-Dateien einschließlich der Abhängigkeiten. Die Hauptsätze verwenden höchstens propext, Classical.choice und Quot.sound. Die Dichteberechnung und die Falltabellen sind separate mathematische beziehungsweise rechnerische Ergebnisse.

Die Datei classes.csv enthält die Zertifikate, die früheste zulässige Zielposition als R_min, die Restklasse von $T$ und ein Startpaar. Eine Zeile gilt bei größerem $R$ weiterhin als Kandidat, kann aber von einem günstigeren Zertifikat verdrängt werden. densities.csv zählt die jeweils optimalen Restklassen. previous.csv enthält die Vergleichsspalten aus dem Archiv Nr. 2933302. Große Ganzzahlen beim Tabellenimport als Text lesen.

Im entpackten Verzeichnis mit Bash, Lean 4.19.0 und Python ab 3.8 ausführen.

```bash
sha256sum -c SHA256SUMS
bash check.sh
python3 dual.py
python3 verify.py
python3 compare.py
sha256sum -c SHA256SUMS
```

**Offen bleibt die Collatz-Vermutung.** Wenn jeder Start größer als 1 die Bahn eines kleineren positiven Starts trifft, folgt die Vermutung durch starke Induktion. Der Beweis über den Klassenbestwert liefert diese Existenz für beliebig große Klassenmitglieder. Für jeden einzelnen Start fehlt weiterhin eine Erfolgsgarantie.
