# Collatz · Wie schnell treffen sich zwei Bahnen?

**Forschungsnotiz vom 18. Dezember 2026** · [Projektboard und Lean-Code](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=2830128) · [Zielaussage](https://lefttosolve.com/p/CollatzConjecture.collatz_conjecture)

**Ergebnis.** Unterhalb von $2^{400}$ trifft jeder Startwert $n>1$ bis auf höchstens $5\cdot 2^{380}$ Ausnahmen die Bahn eines kleineren positiven Startwerts. Auf beiden Bahnen reichen dafür jeweils höchstens 4 000 gewöhnliche Schritte. Die Aussage folgt aus einem allgemeinen Satz für beliebig große Bereiche. Ob noch ein kleinstes Gegenbeispiel unter den Ausnahmen sein kann, bleibt offen.

## Zwei Uhren und eine gemeinsame Frist

Die gewöhnliche Collatz-Abbildung $C$ halbiert gerade Zahlen und schickt ungerade Zahlen auf $3n+1$. Die verkürzte Abbildung $S$ fasst bei ungeradem Eingang den Schritt auf $3n+1$ und die unmittelbar folgende Halbierung zusammen. Ein Schritt mit $S$ braucht also einen oder zwei Schritte mit $C$.

Es seien $r,s$ ganze Zahlen mit $r\ge3$ und $2^s\ge r$. Setze

$$H=2^{20r},\qquad T=20rs,\qquad K=5\cdot2^{19r}.$$

Der Lean-Satz `compressed` zeigt, dass jede Liste mit Einträgen aus $[0,H)$ und paarweise verschiedenen Endwerten unter $S^T$ höchstens $K$ Einträge hat. Pro Endwert kann man also höchstens einen kleinsten positiven Startwert auswählen. Für jeden weiteren Startwert $n$ mit demselben Endwert gibt es einen positiven Start $b<n$ mit

$$S^T(n)=S^T(b),\qquad C^i(n)=C^j(b)\quad\text{für gewisse }i,j\le 2T.$$

Die gewöhnlichen Zeiten $i$ und $j$ dürfen verschieden sein. Der Satz `exceptions` beschränkt die Anzahl der Starts ohne ein solches Treffen. Die folgende Tabelle setzt $s=\lceil\log_2 r\rceil$. Die letzte Spalte bezieht sich auf alle $H$ Plätze im Intervall einschließlich der Null.

| $r$ | Obergrenze des Bereichs, exklusiv | Schritte je Bahn, höchstens | Obergrenze der Ausnahmen | $100K/H$ |
|---:|---:|---:|---:|---:|
| 8 | $2^{160}$ | 960 | $5\cdot 2^{152}$ | 1,953125 % |
| 10 | $2^{200}$ | 1 600 | $5\cdot 2^{190}$ | 0,48828125 % |
| 20 | $2^{400}$ | 4 000 | $5\cdot 2^{380}$ | 0,0004768372 % |
| 32 | $2^{640}$ | 6 400 | $5\cdot 2^{608}$ | 0,0000001165 % |

Die Anteilswerte sind gerundet. Es handelt sich um bewiesene Obergrenzen. Die Rechnung setzt keine statistische Unabhängigkeit und keine empirische Obergrenze für Bahnhöhen voraus.

## Wie der Beweis die Anzahl der Endwerte begrenzt

**1. Hohe Endwerte brauchen ein großes Gewicht.** Für jeden verkürzten Schritt multiplizieren wir das bisherige Gewicht bei geradem Eingang mit 70 711, sonst mit 122 475. Sei $W$ das Produkt nach $20q$ Schritten. Für $x<2^{m+2j}$, $S^{20q}(x)\ge2^m$ und $m\ge16+12q$ gilt

$$2^j W\ge 100000^{20q}.$$

Oberhalb von 40 000 folgt das aus einer Schranke für das Verhältnis aufeinanderfolgender Werte. Tritt vorher eine kleinere Zahl auf, gilt für den Rest der Bahn $S(x)+1\le3(x+1)/2$. Wegen $(3/2)^{20}<2^{12}$ bleibt der Endwert dann unter der verlangten Höhe. So deckt die Abschätzung auch kleine Startwerte ab.

**2. Nur wenige Startwerte können so viel Gewicht besitzen.** Für $M=m+2j\ge20q$ ist die Summe aller Gewichte unterhalb von $2^M$ höchstens $193186^{20q}2^{M-20q}$. Das folgt durch wiederholtes Aufteilen nach geraden und ungeraden Eingängen. Mit $193186^{20}\le100000^{20}2^{19}$ ergibt sich eine Obergrenze von $2^{M-q+j}$ für die Zahl der hohen Endwerte. Alle übrigen liegen unter $2^{M-2j}$.

**3. Die nächste Runde verkleinert den Bereich stärker.** Wir behalten zunächst nur einen Start pro verschiedenem Endwert zur Zeit $T$. Diese Bahnen bleiben bis dahin untereinander verschieden. In der ersten Runde nutzen wir $q=r$ und $j=1$. Höchstens $2^{19r+1}$ hohe Endwerte müssen separat gezählt werden. Im Restbereich setzen wir für $e=0,1,2,\ldots$ jeweils

$$j=2^e,\qquad M=20r-2j,\qquad q=r+e-j.$$

Solange $M>19r$ gilt, senkt die Runde den Exponenten um $2j$ und kostet höchstens $2^{19r-e}$ separat gezählte Werte. Nach höchstens $s$ Runden insgesamt ist der Exponent höchstens $19r$. Jede Runde benötigt höchstens $20r$ verkürzte Schritte. Die erste Runde, die geometrische Summe und die verbliebenen Werte ergeben zusammen höchstens $(2+2+1)2^{19r}=K$.

## Was für einen einzelnen Start feststeht

Der Satz `visits` begrenzt bei einer wiederholungsfreien verkürzten Bahn alle Besuche unterhalb von $H$ zusammen auf $K$. Zwischenzeitliche Ausflüge über $H$ ändern die Schranke nicht.

Für **jeden** Start $n>1$ gilt nach `alternative` mindestens eine der folgenden Aussagen.

1. Innerhalb von $2(K+T)$ gewöhnlichen Schritten fällt die Bahn unter $n$.
2. Innerhalb von $2(K+T)$ gewöhnlichen Schritten wiederholt sich ein Wert und die Bahn erreicht niemals 1.
3. Innerhalb von $2K$ gewöhnlichen Schritten erreicht die Bahn mindestens $H$.

Die zweite Aussage beschreibt ein mögliches Gegenbeispiel. Der Beweis zeigt, wie man es bei einer Wiederholung ohne vorherigen Abstieg erkennen würde. Er weist kein solches Beispiel nach. Die dritte Aussage lässt eine unbegrenzt wachsende Bahn zu. Die Trichotomie ist damit keine universelle Abstiegsfrist.

## Einordnung und Nachprüfung

Der vorangegangene [Projektbeitrag 2827882](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=2827600) liefert die Paritätsgewichte. Die neue Datei enthält die benötigten Grundlagen vollständig. Ab der Definition `go` beginnt der Beweis für die gemeinsamen Endwerte.

Die Arbeit [A power improvement for uniform Collatz interval compression](https://rstation.ai/problems/collatz/papers/28) behandelt in Satz 1 auch verschobene Intervalle und unterscheidet zusätzlich die Zahl der ungeraden Schritte. Sie gibt für Intervalllänge $2^k$ bei $k^2$ Schritten eine asymptotisch stärkere Schranke an. Hier geht es um Anfangsintervalle mit $k=20r$, ohne diese Zusatzinformation, bei $k\lceil\log_2(k/20)\rceil$ Schritten und mit explizitem Faktor 5. Aus diesem Vergleich lässt sich keine wissenschaftliche Priorität ableiten.

**Offene Lücke.** Ein kleinstes Gegenbeispiel könnte zu keiner Zeit eine Bahn mit kleinerem positivem Start treffen. Es wäre daher für jede Frist der kleinste positive Vertreter seines Endwerts. Dass der Anteil solcher Vertreter gegen null geht, schließt eine einzelne feste Zahl nicht aus.

**Veröffentlichung.** Die Beiträge 2830428, 2830429, 2830435, 2830441 und 2830444 ergeben zusammen die vollständige Datei. Der zurückgelesene Text stimmt bytegenau mit dem geprüften Quelltext überein. Beitrag 2830471 dokumentiert Ergebnis und Lücke. Die Prüfung mit `lean CollatzCompression.lean` verwendet Lean 4.19.0 und `Std`. Die Axiomabfragen liefern für die vier geprüften Hauptsätze nur Teilmengen von `propext`, `Quot.sound` und `Classical.choice`.

SHA-256 von `CollatzCompression.lean`  
`c3736905f3b71e5a5061409ee71058c2153ad83bb633d451d78172197e24a430`
