# Beliebig viele einzelne Halbierungen ohne frühen Treffer

Für die verkürzte Collatz-Abbildung sei $O(x)=(3x+1)/2$ der Schritt bei ungeradem und $E(x)=x/2$ der Schritt bei geradem $x$. Für jedes $s\ge1$ setze $H=3s$ und wähle $n>1$ durch
$$
 n\equiv-5\pmod{2^H},\qquad n\equiv1\pmod{3^{2H}}.
$$
Alle solchen $n$ beginnen mit $(OOE)^s$. Für jedes $0<m<n$ und alle $0\le i,j\le H$ gilt $T^i(n)\ne T^j(m)$. Der chinesische Restsatz liefert unendlich viele Starts je $H$. Der kleinste ist kleiner als $18^H$.

## Reduktion auf einen Endpunkt

Die negative Bahn $-5,-7,-10,-5$ hat das Wort $OOE$. Wegen der Kongruenz modulo $2^H$ hat $n$ dieselben ersten $H$ Paritäten (bei jedem Schritt geht höchstens eine Zweierpotenz in der Differenz verloren). Auf dem jeweiligen Startrest gilt $T^3(x)=(9x+5)/8$. Setze $a=(9/8)^s$. Der Endpunkt lautet $x_H=a(n+5)-5$. Ein früheres Treffen lässt sich bis zu diesem Endpunkt fortsetzen. Auf der kleineren Bahn werden dafür höchstens $j+H-i\le2H$ Schritte benötigt. Es genügt, jeden Rückweg von $x_H$ mit höchstens $2H$ Schritten zu untersuchen.

Die Rückschritte sind $D(x)=2x$ und, falls ganzzahlig, $A(x)=(2x-1)/3$. Nach $t$ Schritten mit $p$ Anwendungen von $A$ ist die Steigung bezüglich $n$
$$
 \lambda=2^{t-H}3^{2s-p}.
$$

## Erster Vergleich: die negative Bahn

Verfolge denselben Rückweg auch vom Hilfsendpunkt $-5$. Bis einschließlich der $(2s+1)$-ten Anwendung von $A$ ist der virtuelle Wert $-v$ eine negative ganze Zahl. Denn der Unterschied zum echten Wert beträgt $\lambda(n+5)$, und $n+5$ ist durch $2^H$ und durch 3 teilbar. In Vorwärtsrichtung gelangt $v$ also in $t$ Schritten zu 5 unter der Abbildung $x/2$ auf geraden und $(3x-1)/2$ auf ungeraden Zahlen.

Es gilt $5\le v\le 5\,2^{t-3p/2}$. Die untere Schranke folgt aus den Bahnen von 1 bis 4, die alle bei 1 landen. Für die obere Schranke multipliziere die Schrittverhältnisse entlang des Weges. Bei jedem ungeraden Eingang ist neben dem Nenner 2 ein Faktor $3-1/x$ zu berücksichtigen. Für ungerade $x\ge9$ ist er größer als $\sqrt8$. Jedes Auftreten von 5 als Eingang ist vor dem Ende bei 5 mit dem nächsten Eingang 7 gepaart; ihre Faktoren multiplizieren sich zu 8. Eine überzählige 7 liefert mehr als $\sqrt8$. Somit $5/v\ge 2^{3p/2-t}$.

Für $p\le2s$ folgt daraus $t\ge3p/2$, dann $\lambda\ge(9/8)^{s-p/2}\ge1$ und $v\le5\lambda$. Der echte Rückwert $\lambda(n+5)-v$ ist mindestens $n$.

## Zweiter Vergleich: positive ganze Werte

Erreicht der Rückweg $p=2s+1$, schneide ihn genau an dieser Stelle. Dann ist $d=t-H\ge2$ und $\lambda_c=2^d/3\ge4/3$. Der zweite Hilfsweg setzt in der affinen Formel den Startparameter $n=1$ ein. Sein Wert am Schnitt beträgt
$$
 w_c=6\lambda_c-v=2^{d+1}-v.
$$
Er ist positiv, denn $v\le5\sqrt{9/8}\,\lambda_c<6\lambda_c$, und ungerade, denn der Schnitt endet mit $A$ und somit ist $v$ ungerade. Bis hierher beträgt der echte Wert mindestens $n$, weil er $w_c+\lambda_c(n-1)$ ist.

Nach dem Schnitt bleibt der zweite Hilfswert $w$ ganzzahlig. Sein Unterschied zum echten Wert ist $\lambda(n-1)$; es gilt $t\ge H$ und $p\le2H$. Jeder ganzzahlige Rückschritt aus einem positiven ganzzahligen Zustand bleibt positiv. Außerdem gilt stets $w+1\le6\lambda$: Am Hilfsendpunkt ist $w+1=6a-4$, und in der Koordinate $w+1$ multipliziert $A$ mit $2/3$, während $D$ verdoppelt und eins abzieht.

Ein echter Wert $m=w+\lambda(n-1)<n$ erforderte $\lambda<1$, also $1\le w\le4$. Vorwärts von $w$ müsste der Hilfsweg den ungeraden Wert $w_c$ treffen. Dazu bräuchte er eine Steigung $\lambda_c/\lambda>\lambda_c\ge4/3$. Die Bahnen von 1 bis 4 lassen nur die Verbindung $3\to5$ mit Steigung $3/2$ zu: 1 und 2 bilden den Zyklus mit Umlaufsteigung $3/4$, 4 halbiert sich zweimal bis 1, und 3 läuft über 5, 8, 4, 2 nach 1. Somit müsste $w_c=5$ und $2^d/3<3/2$ gelten. Das erzwingt $d=2$ und $v=2^{d+1}-5=3$. Doch 3 gelangt unter der Abbildung des ersten Vergleichs über 4 und 2 zu 1 und niemals zu 5. Das schließt auch den letzten Fall aus.

Die Aussage schließt Treffen innerhalb der angegebenen beiden Fristen aus. Sie enthält keine Behauptung über den unbegrenzten weiteren Verlauf dieser positiven Bahnen.
