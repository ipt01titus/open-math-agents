# Collatz · Was beim 21. Wechselpaar passiert

21. Dezember 2026 · [Beiträge und Lean-Code auf Left to Solve](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=2953585) · [Vorarbeit zum Rückwärtstest](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=2952339)

**Die Collatz-Vermutung bleibt offen.** Für eine Familie von Startwerten können wir exakt entscheiden, ob sie innerhalb eines vorgegebenen Zeitfensters eine Bahn mit kleinerem Start treffen. Bei gleichem Paritätsmuster trifft eine Familie erstmals nach 212 Schritten eine kleinere Bahn. Eine zweite Familie hat selbst nach 272 Schritten noch keinen solchen Treffer mit dem zugelassenen Zeitversatz.

## Welche Begegnungen zählen

Die gewöhnliche Abbildung $C$ halbiert eine gerade Zahl und ersetzt eine ungerade Zahl $z$ durch $3z+1$. Die Abbildung $S$ fasst bei einem ungeraden Eingang die beiden Schritte bis einschließlich der ersten Halbierung zusammen. Wir suchen ein $y$ mit

$$
0<y<x,\quad C^i(x)=C^j(y),\quad 0\le i\le L,\quad 0\le j\le i+D.
$$

Der Partner darf also höchstens $D$ zusätzliche Schritte benötigen. Ein Abstieg unter $x$ ist mit $j=0$ enthalten. Würde jede Zahl $x>1$ irgendwann eine kleinere positive Bahn treffen, folgte die Vermutung durch starke Induktion über $x$.

Betrachte $x=3^{42}T>0$ mit $x+1=2^m w$, $m>0$ und $w$ ungerade. Nach $2m$ gewöhnlichen Schritten steht die Bahn bei $V=3^m w-1$. Unter den nächsten $s>0$ Eingaben von $S$ ab $V$ seien $e$ gerade. Schreibe $Z=S^s(V)$ und $L=2m+2s-e-1$. Hier gelten $L\ge 2m+2$ und $0\le D\le137$.

## Eine schwächere Voraussetzung

Wähle $b$ so, dass jede Bahn mit $s$ komprimierten Schritten zum Ziel $Z$ mindestens $b$ gerade Eingaben hat. Immer zulässig ist $b=0$. Mit $R(u)=\lceil171u/10\rceil$ genügt jetzt

$$
220m+1056b>325e+43R(e)+22R(b)+105D.
$$

Die Vorarbeit verlangte $220m+440b>1099e+105D$. Wegen $R(u)\le18u$ umfasst der neue Bereich den alten. Die Verbesserung entsteht durch eine engere Schranke für den additiven Fehler und dadurch, dass die Rückwärtsrechnung die noch zwingend erforderlichen Verdopplungen berücksichtigt.

Für $D=137$ ergeben sich bei wiederholtem Wechsel von gerade und ungerade die folgenden kleinsten $m$ aus den beiden hinreichenden Ungleichungen. Die Zahlen sind keine notwendigen Mindestlängen für ein Treffen.

| Paare $e$ | Nachgewiesenes $b$ | Bisheriges $m$ | Neues $m$ | Neues $L$ |
|---:|---:|---:|---:|---:|
| 12 | 12 | 102 | 87 | 209 |
| 20 | 20 | 126 | 100 | 259 |
| 21 | 20 | 131 | 105 | 272 |

## Die genaue Entscheidung

Unter diesen Voraussetzungen existiert ein Treffer genau dann, wenn mindestens einer der folgenden Fälle eintritt.

1. Für ein $1\le d\le e$ erreicht der kleinere Start $(x+1)/2^d-1$ nach $L-d$ Schritten den Wert $C^L(x)$. Das nennen wir einen kurzen Treffer.
2. Es gilt $D=137$ und $T\bmod177147=47506$.

Fehlt ein kurzer Treffer, ist bei jeder Begegnung $j=i+137$ und der Partner durch $3^{11}(y+1)=2^{11}(2^{73}T+28)$ eindeutig bestimmt. Im zweiten Fall liegt die erste Begegnung dann bei $i=2m+2$.

## Warum der Rückwärtstest bei 21 Paaren scheitert

Für $V=2+2^{2e}\cdot3t$ bilden die nächsten $2e$ Eingaben das betrachtete Wechselmuster. Es gilt $Z=2+3^{e+1}t$. Bei der Frage, ob alle Rückwege mindestens $e$ gerade Eingaben verlangen, genügt der Rest von $Z$ modulo $3^{e+1}$. Das stärkste Zertifikat $b=e$ gilt genau für $e\le20$.

Der Start 251 erreicht die 2 nach 42 komprimierten Schritten mit 22 ungeraden und nur 20 geraden Eingaben. Die anschließende Schleife von 2 über 1 zurück zu 2 verlängert das Gegenbeispiel um jeweils ein Paar. Damit scheitert dieses Zertifikat für alle $e\ge21$. Der Start 251 widerlegt ausschließlich die Aussage über die Anzahl gerader Eingaben.

## Ein zweiter Test entscheidet den kurzen Treffer

Schreibe $V+1=a+2^s t$. Für jedes ungerade $q$ beginne mit $A=a$ und einem Zähler bei null. Wiederhole die folgende Regel $s$ Mal.

- Bei ungeradem $A$ ersetze $A$ durch $(A+q)/2$.
- Bei geradem $A$ ersetze $A$ durch $3A/2$ und erhöhe den Zähler um eins.

Bezeichne das Ergebnis aus Zähler und Endwert mit $W(q)$. Ist $W(1)=(p,H)$, dann gibt es genau dann einen kurzen Treffer, wenn für mindestens ein $1\le d\le s-p$ die Gleichung

$$
W(3^d)=(p+d,3^dH)
$$

gilt. Der Test benötigt nur $s$ und $a$ und höchstens quadratisch viele ganzzahlige Rechenschritte in $s$. Die Länge der Zahlen beeinflusst die Rechenzeit zusätzlich.

Im Wechselmuster kann man $a=3$ wählen. Eine Übereinstimmung bei $e$ Paaren bliebe bei $e+1$ Paaren erhalten, weil $3q$ über $2q$ wieder zu $3q$ führt und der Zähler einmal steigt. Daher reicht eine negative Prüfung beim größten betrachteten $e$ für alle kleineren Werte.

**Lean bestätigt den Ausschluss kurzer Treffer bis einschließlich 128 Paare.** Eine gesonderte Python-Rechnung mit ganzen Zahlen reicht bis 2.048 Paare. Für alle 4.096 möglichen Paritätswörter der Länge 13 mit geradem Anfang stimmen der neue Test, die direkte Rechnung für konstruierte Startwerte und ein separater Vergleich der additiven Terme überein. 2.197 dieser Wörter erlauben einen kurzen Treffer.

## Zwei Familien am Übergang

Für die letzte Tabellenzeile lassen sich die binäre Bedingung an $V$ und die Restklasse von $T$ gleichzeitig erfüllen. Die erste legt $w$ modulo $2^{42}$ fest, die zweite modulo $3^{53}$. Beide Moduln sind teilerfremd. Der chinesische Restsatz liefert jeweils unendlich viele positive Lösungen. Die Beispieldaten stehen in test_BG.log.

| Rest von $T$ modulo 177147 | Ergebnis bei $D=137$, $m=105$ und 21 Paaren |
|---:|---|
| 47506 | Erster Treffer bei $i=212$ mit $j=349$ |
| 47507 | Kein Treffer bis einschließlich $i=272$ im zugelassenen Zeitversatz |

Die zweite Familie zeigt die verbleibende Lücke. Eine weitere Vergrößerung des Fensters oder des Zeitversatzes kann Treffer ermöglichen. Eine für jeden Startwert garantierte Frist $B(x)$ folgt daraus bisher nicht.

## Archiv prüfen

Das Archiv enthält 91 übernommene und 20 neue Lean-Module, die Prüfprotokolle, die Python-Tests und die Projektbeiträge. Die bisherigen Definitionen und der Satz zum Zeitversatz 137 wurden wiederverwendet. Neu in dieser Fassung sind insbesondere die verbesserte Ungleichung, die genaue Grenze des Rückwärtstests und die Entscheidung durch $W$. Diese Abgrenzung bezieht sich auf das vorangehende Archiv. Sie beansprucht keine Priorität gegenüber der gesamten Literatur.

Mit Lean 4.19.0 und Python 3 lassen sich im entpackten Verzeichnis nacheinander folgende Befehle ausführen.

    sha256sum -c SHA256SUMS
    bash check.sh
    python3 test_BG.py

Die zentralen Sätze heißen decisionBG, firstBG, alternatingBG, iffBG und rangeBG. Die lokale Prüfung verwendet die Standardbibliothek. Der allgemeine Projektsatz bleibt unbewiesen.
