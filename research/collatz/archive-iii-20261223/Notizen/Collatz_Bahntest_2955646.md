# Collatz · Ein Test für beliebig lange Wechselmuster bei festem Zählerunterschied

21. Dezember 2026 · [Veröffentlichte Beiträge](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=2955290) · [Vorarbeit zum Treffkriterium](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=2953585)

**Die allgemeine Collatz-Vermutung bleibt offen.** Für eine bestimmte Art der Begegnung mit einer kleineren Bahn lässt sich jetzt bei festem Zählerunterschied über alle Längen des Wechselmusters zugleich entscheiden, sobald eine zugeordnete ganzzahlige Bahn die 2 erreicht. Die frühere Lean-Prüfung reichte bis 128 Paare. Die neue Grenze liegt bei 3.913 Paaren.

| Aussage | In Lean bewiesen | Mit zusätzlicher Ganzzahlrechnung |
|---|---:|---:|
| Ausgeschlossene positive Zählerunterschiede $d$ bei beliebig vielen Paaren | bis 1.024 | bis 32.768 |
| Ausgeschlossene Paarzahlen $e$ für alle zulässigen $d$ | bis 3.913 | bis 125.118 |

Die größere Spalte beruht auf einer separaten Rechnung mit GMP. Lean prüft den mathematischen Schluss aus den erforderlichen Einzelfällen. Die Auswertung aller 16.384 ungeraden Fälle dieser Spalte erfolgte außerhalb von Lean.

## Welche Treffer gemeint sind

$C$ halbiert eine gerade Zahl und ersetzt eine ungerade Zahl $z$ durch $3z+1$. Die kürzere Abbildung $S$ fasst nur bei ungeradem Eingang den folgenden Halbierungsschritt mit dem ersten Schritt zusammen.

Wie in der Vorarbeit schreiben wir $x+1=2^m w$ mit $m>0$ und $w$ ungerade. Nach $2m$ gewöhnlichen Schritten gilt $V=3^m w-1$. Wir betrachten ab dort $e$ Paare von jeweils einem geraden und einem ungeraden Eingang von $S$. Dies entspricht $V+1=3+4^e u$ für ein ganzzahliges $u\ge0$. Wir setzen $s=2e$ und $L=2m+3e-1$.

Ein **kurzer Treffer** ist eine Gleichheit

$$
C^{L-d}\left(\frac{x+1}{2^d}-1\right)=C^L(x),\qquad 1\le d\le e.
$$

Die Übertragung auf diesen Treffer nutzt den Satz iffBG aus dem Vorgängerarchiv. Dazu seien $x\ge255$, $3\mid x$, $e>0$ und $D\ge0$ ganzzahlig. Sei $b$ eine Untergrenze für die Zahl gerader Eingaben auf allen $s$ Schritte langen $S$-Bahnen zum Wert $S^s(V)$. Mit $R(v)=\lceil171v/10\rceil$ wird vorausgesetzt

$$
220m+1056b>325e+43R(e)+22R(b)+105D.
$$

Man kann $b=D=0$ wählen, wenn die Ungleichung dann erfüllt ist. Die folgenden Aussagen über den Hilfstest selbst benötigen diese Voraussetzung nicht. Andere kleinere Partner, insbesondere solche mit Zeitversatz, sind durch das Ergebnis allein nicht ausgeschlossen.

## Der neue Beweis

Beginne mit $A=3$, $q=3^d$ und Zähler null. Ersetze bei ungeradem $A$ den Wert durch $(A+q)/2$. Bei geradem $A$ ersetze ihn durch $3A/2$ und erhöhe den Zähler um eins. Gesucht ist für irgendein zulässiges $d$ nach $2e$ Schritten das Ergebnis $(e+d,3q)$ aus Zähler und Endwert. Der Satz iffBG liefert diese Äquivalenz für die Existenz eines kurzen Treffers.

**Erste Vereinfachung.** Die Werte $2j+1$ und $2j+2$ von $d$ liefern dieselbe Trefferentscheidung im Hilfstest. Für ungerades $d$ ist $q\equiv3\pmod4$. Nach zwei Schritten steht der Test für $q$ bei $(3+3q)/4$, der für $3q$ beim Dreifachen mit einem zusätzlichen Zählerschritt. Danach bleibt dieses Verhältnis erhalten.

**Zweite Vereinfachung.** Bei ungeradem $d$ muss $3^{e+d}<4^e$ gelten. Nach den beiden Anfangsschritten multipliziert jeder Zählerschritt mit $3/2$, jeder andere mindestens mit $1/2$. Einsetzen des Zielwerts liefert die strikte Schranke. Wegen $4^{42}\le3^{53}$ folgt $42d<11e$.

**Übergang zu ganzen Zahlen.** Kürze den Anfangsbruch $3/3^d$ zu $1/3^{d-1}$. Auf dem Bruch $A/Q$ rechne solange $Q>1$ wie folgt.

- Bei ungeradem $A$ wird $A$ durch $(A+Q)/2$ ersetzt.
- Bei geradem $A$ werden $A$ durch $A/2$ und $Q$ durch $Q/3$ ersetzt.

Der Zähler des Bruchs bleibt teilerfremd zu 3. Der erste Zweig halbiert den positiven Abstand zu $Q$, bis der zweite Zweig eintreten muss. Der zweite Zweig verkleinert den Nenner. Damit erreicht man nach endlich vielen Schritten $t$ einen Wert $n+1$ mit Nenner eins. Das ist der Inhalt von enterBH.

Falls $n$ unter $S$ nie die 2 erreicht, kann dieser Wert von $d$ keinen Treffer liefern. Andernfalls sei $k$ die erste Schrittzahl bis zur 2 und $p$ die Zahl ungerader Eingaben in diesen $k$ Schritten. Der Satz startTimeBH liefert die genaue Bedingung

$$
2p-k=t+2\qquad\text{und}\qquad t+k\le 2e.
$$

Die erste Gleichung hängt überhaupt nicht von $e$ ab. Bei jedem weiteren Umlauf von 2 über 1 zurück zu 2 wachsen $p$ um eins und $k$ um zwei. Deshalb bleibt $2p-k$ unverändert.

## Was die Prüfungen ergeben

Für die ungeraden $d$ bis 1.023 bestätigt der Lean-Kernel nach $2(\lfloor3d/2\rfloor+25)$ Schritten im ursprünglichen Test entweder den Fixpunkt $q$, den Wert $2q$ oder den Wert $3q$ mit zu kleinem Zähler. Alle drei Ausschlussgründe bleiben beim Anhängen weiterer Paare erhalten. Ein früherer Treffer hätte sich ebenfalls fortgesetzt. Deshalb gilt der Ausschluss bei jeder Länge. Der erste verbleibende ungerade Wert ist mindestens 1.025. Aus $42d<11e$ folgt dann $e\ge3914$.

Die GMP-Rechnung erfasst alle 16.384 ungeraden $d$ bis 32.767. Bei $d=1$ ergibt sich $n=0$, das die 2 nie erreicht. Unter allen übrigen 16.383 Fällen treten 61 verschiedene positive $n$ auf. Das größte ist 2.527 bei $d=6013$. Alle erreichen 2. Der größte Wert von $2p-k-t-2$ ist $-6$. Eine zweite Implementierung hat 642 Übergänge mit unverändertem Nenner und sämtliche ganzzahligen Folgebahnen überprüft.

Somit bleibt rechnerisch als kleinster möglicher ungerader Wert 32.769. In der ersten Fassung des Beitrags 2955631 stand beim Quotienten ein falsches Vergleichszeichen. Beitrag 2955646 korrigiert dies. Es gilt exakt $42\cdot32769=11\cdot125118$. Die strikte Ungleichung erzwingt $e>125118$.

Für $1\le n\le10\,000\,000$ ergab eine unabhängige Berechnung als Maximum von $2p-k$ den Wert 84. Ein noch möglicher Treffer verlangt $t\ge d-1\ge32768$ und damit $2p-k\ge32770$. Er müsste also bei einem Übergangswert $n>10\,000\,000$ auftreten. Es fehlt ein allgemeiner Beweis, der solche Fälle ausschließt oder entscheidet.

## Nachprüfung

Das eigenständig kompilierbare Archiv verwendet Lean 4.19.0 mit Std. CollatzSplice stammt aus der Vorarbeit. CoreBH übernimmt die dort definierten walkBG, matchBG, existsBG und moreBG. BridgeBH übernimmt walkSpecBG. Die neue Untersuchung greift auf genau diese Definitionen zurück. Das frühere Archiv Collatz_2954185.zip enthält den umfangreicheren Beweis der Übertragung auf gewöhnliche Startwerte.

Im entpackten Verzeichnis lassen sich die Dateien und Berechnungen wie folgt prüfen.

    sha256sum -c SHA256SUMS
    bash check.sh
    bash compute.sh

Für den letzten Schritt werden Python 3, ein C++17-Compiler auf einer Plattform mit 64-Bit unsigned long und GMP mit C++-Unterstützung benötigt. Die Datei certificate.txt enthält je Zeile $d,t,n,k,p,2p-k-t-2$. Der Sonderfall mit $n=0$ endet auf zero. Die drei Textdateien mit den Projektbeiträgen dokumentieren auch die Berichtigung und die noch fehlende Aussage. Die zusätzliche lokale Datei CollatzTransferBH prüft die Rechnung mit dem korrigierten Grenzwert unter der expliziten Annahme der außerhalb von Lean berechneten Fälle.
