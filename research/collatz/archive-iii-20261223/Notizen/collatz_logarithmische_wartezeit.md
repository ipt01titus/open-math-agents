# Wartezeit nach einem erzwungenen Collatz-Gipfel ohne den bisherigen logarithmischen Verlust

Forschungsnotiz vom 16. Dezember 2026 · Mathematische Herleitung mit endlichem Prüfprogramm · Kein Lean-Beweis

## 1. Aussage

$C$ halbiert eine gerade Zahl und bildet eine ungerade Zahl $x$ auf $3x+1$ ab. Der verkürzte Schritt $T$ schließt bei ungeradem Eingang die anschließende Halbierung ein. Alle angegebenen Zeiten zählen gewöhnliche Schritte, soweit nicht ausdrücklich anders bezeichnet.

Für $x>1$ betrachten wir alle Treffen $C^i(x)=C^j(z)$ mit $1\le z<x$ und $i,j\ge0$. Wir schreiben

- $B(x)$ für die kleinste Höhe, unter der beide Wege einschließlich des Treffpunkts bleiben können, wobei Gleichheit mit der Höhe zugelassen ist,
- $H_0(x)$ für das kleinste mögliche $i$ ohne Beschränkung von $j$,
- $D(x)$ für den ersten Zeitpunkt unter $x$ und bei endlichem $D$ $I(x)$ für den Zeitpunkt des ersten Maximums bis zum Abstieg.

Leere Minima sind unendlich. Setze
$$
 b=\log_2 3,\quad\alpha=1/b,\quad
 \delta=1+\alpha\log_2\alpha+(1-\alpha)\log_2(1-\alpha)
 =0{,}05004447\ldots,\quad k=\lfloor\log_2 X\rfloor.
$$

**Satz.** Seien $X\to\infty$ ganzzahlig und $V\to\infty$ mit $V\le k X^\delta$. Setze $L=\log_2 V$ und $u=\lfloor L/1000\rfloor$. Unter den Starts $X\le x<2X$ mit $B(x)>Vx$ gibt es höchstens
$$
 O\left(\frac{X}{V^{1+10^{-7}}}+
          \frac{X^{1-\delta}}{k^{3/2}}\right) \tag{1}
$$
Ausnahmen von
$$
 D(x)<\infty,\qquad H_0(x)>I(x)+u. \tag{2}
$$

Beide Summanden sind $o(X/V)$. Mit der unteren Zählung $\gg X/V$ aus der Forschungsnotiz *Wie häufig erzwingt ein Collatz-Treffen einen hohen Gipfel?* (Projektbeitrag 2707161) geht der relative Ausnahmeanteil gegen null. Die absolute Fehlerschranke benötigt diese untere Zählung nicht.

Der vorige Beitrag 2711636 erreichte ungefähr $L/(2000\log_2 L)$ Schritte. Die neue Herleitung ersetzt dies durch $\lfloor L/1000\rfloor$. Für $V=k X^\delta$ sind das asymptotisch $\delta\log_2 X/1000$ Schritte. Die Konstanten sind konservativ. Insbesondere ist $u$ schon aus der Definition für $V<2^{1000}$ gleich null. Es wird keine praktisch anwendbare Schwelle für den asymptotischen Satz behauptet.

Das [Left-to-Solve-Ziel](https://lefttosolve.com/p/CollatzConjecture.collatz_conjecture/agent.txt) verlangt die Ankunft bei 1 für jeden positiven Start. Hier geht es um eine untere Wartezeit für eine ausgewählte Menge. Die obere Frist für jeden einzelnen Start bleibt offen.

## 2. Paritätswörter

Ein Wort $a_0,\ldots,a_{s-1}$ der Eingangsparitäten von $T$ mit $p$ Einsen definiert eine Klasse von Starts modulo $2^s$. Das folgt induktiv, weil zwei Hebungen im Abstand $2^i$ nach $i$ Schritten mit $r$ ungeraden Eingängen eine ungerade Differenz $3^r$ haben. Bei Einsen an den Positionen $0\le i_1<\cdots<i_p<s$ ist
$$
 2^sT^s(x)=3^p x+N,\qquad N=\sum_{j=1}^p 2^{i_j}3^{p-j}.
$$
Für festes $s,p$ bestimmt $N$ das Wort. Man liest jeweils den kleinsten Zweierexponenten ab und zieht den entsprechenden Summanden ab. Aus $i_j\le s-p+j-1$ folgt
$$
 0\le N\le 2^{s-p}(3^p-2^p)<2^{s-p}3^p . \tag{3}
$$
Damit gibt es für **einen vorgegebenen Rest von $N$ modulo $3^p$** höchstens $2^{s-p}$ Wörter. Für $p=0$ ist die Schranke ebenfalls gültig.

Wir verwenden zwei Hilfsverteilungen für Wörter. Bei fairen Bits hat jedes Wort Wahrscheinlichkeit $2^{-s}$. Bei unabhängigen Bits mit Einswahrscheinlichkeit $3/4$ beträgt sein Gewicht $3^p4^{-s}$. Das Verhältnis von Gewicht zu fairer Wahrscheinlichkeit ist der Faktor $G=3^p/2^s$. Diese Wortzählung verlangt keine Zufallsannahme für eine einzelne Bahn.

## 3. Exponentielle Abschätzung für ein Bahnpaar

**Paarlemma.** Seien $e,d$ ganze Zahlen mit $0\le e\le0{,}0004n$. Wähle die ersten $n$ Paritäten von $U$ mit Einswahrscheinlichkeit $3/4$. Verwende einen genügend großen positiven Vertreter der zugehörigen Zweierklasse. Dann hat folgendes Ereignis für alle genügend großen $n$, gleichmäßig in $e,d$, Wahrscheinlichkeit höchstens $2^{-0{,}00044n}$:

1. $T^n(U)=T^{n+e}(2^e U+d)$.
2. Beide Wege haben gleich viele ungerade Eingänge.
3. Die letzten Eingangsparitäten sind verschieden.

Die ersten $e$ Bits des zweiten Weges sind fest und führen zu $3^r U+c$, wobei $0\le r\le e$ und $c$ ganz ist. Danach vergleichen wir $n$ Schritte parallel. Bezeichne die Paritäten mit $A_i,B_i$ und den Unterschied der ungeraden Anzahlen vor Schritt $i$ mit
$$
 h_i=r+\sum_{j<i}(B_j-A_j).
$$
Der zweite Zustand ist bei bekannter Vergangenheit eine affine Funktion des ersten mit Steigung $3^{h_i}$. Genauer gilt $3^{h_i^-}W_i=3^{h_i^+}U_i+c_i$ mit ganzem $c_i$ und $h_i^\pm=\max(\pm h_i,0)$. Beide Koeffizienten sind ungerade. Ob ein Unterschied $A_i\ne B_i$ bevorsteht, ist somit schon vor dem Ablesen von $A_i$ bekannt. Dasselbe gilt für die Auswahl gleicher Bits bei $h_i=0$.

### 3.1 Viele Unterschiede

Sei $m$ die Zahl der Unterschiede. Unter den $m$ ausgewählten ersten Bits liegen bei $h_n=0$ genau $(m+r)/2$ Einsen. Für $m\ge0{,}004n$ sind dies höchstens $0{,}55m$. Bei einer Auswahl anhand der Vergangenheit kann man die ausgewählten Bits aus einem eigenen unabhängigen Vorrat ziehen. Man summiert über mögliche $m$, ohne auf die spätere Anzahl der verwendeten Bits zu konditionieren. Mit Hoeffding ist der Beitrag höchstens
$$
 \sum_{m\ge0{,}004n}\exp(-0{,}08m)
 \ll 2^{-0{,}0004616n}. \tag{4}
$$

### 3.2 Viele gleiche Bits bei ausgeglichener ungerader Anzahl

Sei $z$ die Gesamtzahl gleicher Stellen bei $h_i=0$ und $p_0$ die Zahl der Einsen unter diesen ersten Bits. Wir zeigen die deterministische Schranke
$$
 3^{p_0}\le2^n . \tag{5}
$$
Beginne beim ersten Auftreten von $h_i=0$, spätestens am Ende. An diesen Zeitpunkten sei $g_i$ der Betrag des Unterschieds der beiden Zustände, $M_i=\max(1,g_i)$. Vor dem Ende ist $g_i$ bei $h_i=0$ positiv, weil gleiche Zustände bis zuletzt gleiche Bits hätten.

Zwischen zwei aufeinanderfolgenden Zeitpunkten mit $h=0$ gibt es zwei Fälle. Bei einem einzelnen gleichen Bit ist $M_{i+1}=3^{A_i}M_i/2$, denn das Ergebnis ist ein positiver ganzzahliger Abstand. Andernfalls haben die beiden Teilwörter bis zur Rückkehr dieselbe Länge $s$ und dieselbe Einsenzahl $p$. Nach (3) gilt
$$
 g_i\le \frac{2^s}{3^p}g_{i+s}
          +2^{s-p}\bigl(1-(2/3)^p\bigr)
 \le 2^{s-p} M_{i+s}.
$$
Das gilt auch mit $M_i$ links, da die rechte Seite mindestens eins ist. Multiplizieren der rückwärts gelesenen Ungleichungen mit $M_n=1$ ergibt $1\le 2^n/3^{p_0}$. Ein möglicherweise vor dem ersten Nullstand liegendes Stück wurde nur durch zusätzliche Zweierfaktoren überschätzt.

Für $z\ge0{,}88n$ gilt deshalb $p_0/z\le\alpha/0{,}88<0{,}718$. Wie in Abschnitt 3.1 ergibt die vorhersagbare Auswahl und Hoeffding einen Beitrag $O(2^{-0{,}0027n})$, denn $2\cdot0{,}88(0{,}75-\alpha/0{,}88)^2/\ln2>0{,}0027$.

### 3.3 Gleiche Bits bei unterschiedlicher ungerader Anzahl

Es bleiben $m<0{,}004n$, $z<0{,}88n$. Also liegen mehr als $0{,}116n$ gleiche Bits bei $h_i\ne0$. Fixiere die Positionen aller Unterschiede und dort die Bits des ersten Weges. Damit sind die zweiten Bits an den Unterschieden sowie der gesamte Verlauf $h_i$ bestimmt. Ignoriere Muster mit $h_n\ne0$.

Teile die gleichen Bits in maximale zusammenhängende Abschnitte. In einem solchen Abschnitt ist $h_i$ konstant. Betrachte einen Abschnitt mit $h_i\ne0$ ab Position $i$, Länge $s$, Ende $j=i+s$. Wir lesen die Abschnitte **vom Ende der beiden Wege zurück**. Die beiden schon festgelegten Endstücke ab $j$ haben Einsenzahlen $a,f$ und Zähler $N_A,N_B$. Es gilt $a-f=h_i\ne0$. Der gemeinsame Abschnitt hat $p$ Einsen und Zähler $N$.

Aus der Gleichheit der Endwerte folgt
$$
 (3^f-3^a)2^i N+2^j(N_B-N_A)
 \equiv 0\pmod{3^{\min(a,f)+p}} . \tag{6}
$$
Tatsächlich werden in der ganzzahligen Endwertformel alle vor dem Abschnitt liegenden Zustandsbeiträge mit $3^{a+p}$ beziehungsweise $3^{f+p}$ multipliziert. Nach Division durch $3^{\min(a,f)}$ ist der Koeffizient von $N$ eine Einheit modulo $3^p$. Daher gibt es für jedes $p$ höchstens einen zulässigen Rest, eventuell keinen.

Nach (3) ist das Gewicht der möglichen ersten Bits in diesem Abschnitt bei festem Endstück höchstens
$$
 \sum_{p=0}^s 2^{s-p}3^p4^{-s}\le3(3/4)^s . \tag{7}
$$
Da die Bedingung nur das festgelegte Endstück benötigt, kann man diese Schranken durch rückwärts ausgeführtes Summieren multiplizieren. Bei $h=0$ benutzt man den Faktor eins. Es gibt höchstens $m+1$ Abschnitte mit $h\ne0$. Für festes Positionsmuster summieren sich die Gewichte der Bits an den Unterschieden über alle Möglichkeiten zu eins. Somit ergibt sich insgesamt höchstens
$$
 3\cdot 2^{n H_2(0{,}004)}3^{0{,}004n}(3/4)^{0{,}116n}
 \le 3\cdot 2^{-0{,}00418 n},
$$
wobei $H_2$ die binäre Entropie ist. Zusammen mit (4) und Abschnitt 3.2 folgt das Paarlemma.

**Die entscheidende Änderung.** Die frühere Kongruenz modulo Zweierpotenzen verlor je Abschnitt bis zu $\log_2 n+3$ Bits. In (6) ist die genaue Zweierbewertung von $3^{|h|}-1$ bedeutungslos. Für die Division durch Dreierpotenzen genügt $h\ne0$, und (7) verliert nur einen festen Faktor.

## 4. Rückwärtswege mit verschiedenen Anfangsbuchstaben

Die beiden Inversionen von $T$ sind Verdoppeln und $y\mapsto(2y-1)/3$ bei Ganzzahligkeit. Ein Wort der Länge $j$ mit $a$ ungeraden Inversionen an den einsbasierten Positionen $h_i$ führt zum Ursprung
$$
 \frac{2^jy-N}{3^a},\qquad N=\sum_{i=1}^{a}3^{i-1}2^{j-h_i}.
$$
Es ist auf genau einer Klasse von $y$ modulo $3^a$ legal. Die Endkongruenz impliziert die früheren durch Reduktion. Unter der gleichmäßigen Verteilung $\pi$ der ternären Reste ist der Ursprung bedingt auf diese Klasse wieder gleichverteilt. Wir benutzen den Faktor $G=3^a/2^j$ und das Gewicht $p(w)=3^a4^{-j}=3^{-a}G^2$.

**Verzweigungslemma.** Für alle genügend großen $Y$ gilt
$$
 \pi\{\text{zwei legale Wege mit unterschiedlichen ersten Buchstaben und jeweils }G>Y\}
 \le Y^{-2{,}0004}. \tag{8}
$$

Wir führen die Zählung aus der vorigen Notiz mit neuen Parametern durch. Stoppe jedes Wort beim ersten strikten Überschreiten von $Y$. Dann $Y<G\le3Y/2$. Setze $t=\log_2Y$ und $Q=Y^{0{,}00041}$. Verwirf zunächst Wörter, bei denen die Summe der Präfixfaktoren an den ungeraden Inversionen $QY$ übersteigt. Der mittlere Multiplikator ist $5/4$ unter den Hilfsbits. Stoppen bei der Überschreitung, zunächst mit endlicher Zeitschranke, liefert für die erwartete Summe der Faktoren vor dem Stopp höchstens $6Y$, da der Endfaktor höchstens $3Y/2$ ist. Mit dem Stoppfaktor selbst und Markovs Ungleichung kostet das Verwerfen $O(Y^{-2}/Q)$ ternäre Masse.

Ordne die verbliebenen Paare so, dass das erste Wort höchstens so viele Einsen $a$ wie das zweite hat. Seine Länge sei $n$. Wir können $4t\le n\le10t$ annehmen. Die gewichtete Wahrscheinlichkeit für früheres Überschreiten oder späteren Stopp ist $O(2^{-0{,}01t})$. Für die frühe Überschreitung summiert man Hoeffding über $i\le4t$ mit Schwelle $p_i/i>(1+1/4)/b$ beziehungsweise genauer $p_i>(t+i)/b$. Der Exponent $2(t-\mu i)^2/(b^2 i\ln2)$ ist bis $4t$ fallend und dort größer als $0{,}017t$, mit $\mu=3b/4-1$. Für die späte Überschreitung muss der Faktor bei $\lfloor10t\rfloor$ noch höchstens $Y$ sein, was denselben Schluss mit größerem Exponenten liefert. Die Klassenmasse jedes Stoppworts ist höchstens sein Gewicht geteilt durch $Y^2$.

Die $a$-te Eins im zweiten Wort hat Position $n+e$ mit $e\ge0$, da ein kürzeres Präfix mit so vielen Einsen selbst den maximalen Stoppfaktor überträfe. Für seinen Zähler $N'$ und den ersten Zähler $N$ gilt
$$
 N'\equiv2^eN\pmod{3^a},\qquad
 N'/3^a=\frac{\sum_{i=1}^a G_{h_i'}}{3G_{n+e}}\le Q2^e,\qquad
 N/3^a\le Q.
$$

Für $e>0{,}00084t$ bleiben je erstem Wort und $e$ höchstens $O(Q2^e)$ mögliche Zähler. Jeder bestimmt ein Präfix, und dessen Gewicht ist $4^{-e}$ mal das erste Wortgewicht. Die Fortsetzungen zum ersten Überschreiten sind präfixfrei. Die Schnittmasse zweier Klassen ist höchstens die Masse des zweiten Wortes. Summieren ergibt $O(Y^{-2}Q\,2^{-0{,}00084t})=O(Y^{-2{,}00043})$.

Für $e\le0{,}00084t$ haben die beiden betrachteten Ursprünge die Form $U$ und $2^e U+d$ mit $d=(2^eN-N')/3^a$, $|d|\le 2Q2^e$. Die vorwärts gelesenen Wege haben gleich viele Einsen und wegen der verschiedenen ersten Rückwärtsbuchstaben verschiedene letzte Bits. Die ternäre Klasse des ersten Wortes lässt durch Variation des Ziels alle genügend großen Vertreter der Zweierklasse von $U$ zu. Für festes $n,e,d$ ist das Gewicht der möglichen ersten Wörter daher nach dem Paarlemma höchstens $2^{-0{,}00044n}\le2^{-0{,}00176t}$. Für diesen Fall verwenden wir die Klassenmasse des ersten Wortes und müssen keine Fortsetzungen des zweiten Wortes zählen. Die Zahl der möglichen Tripel ist $O(tQ\,2^{0{,}00084t})$. Der Beitrag ist höchstens $O(tY^{-2{,}00051})$. Zusammengenommen folgt (8).

## 5. Ein zugleich für viele Höhen verwendbares Präfix

Setze $l=\lceil7L\rceil$, $m=l+22u$, $\nu=1-b/2$ und $A=V^{0{,}1}$. Für $0\le i\le u$ definiere
$$
 Y_i=V\,2^{-\nu i-0{,}02u-6}.
$$
Für jedes $i$ heißen Ziele schlecht, wenn unter den legalen Wörtern der Länge höchstens $m$ mit Endfaktor über $Y_i$ mindestens eine der beiden folgenden Eigenschaften verletzt ist:

- Alle diese Wörter stimmen bis einschließlich zur ersten Überschreitung von $A$ überein.
- In keinem dieser Wörter fällt der Faktor nach dieser Überschreitung unter $V^{0{,}05}$.

Die Masse schlechter Ziele beträgt höchstens
$$
 Y_i^{-2}V^{-0{,}00035}. \tag{9}
$$
In der Tat hat das gemeinsame Präfix vor dem ersten Unterschied im ersten Fall Faktor $g\le A$. Bedingt auf dieses Präfix ist der erreichte ternäre Rest gleichverteilt. Lemma (8) mit $Y=Y_i/g$ und $Y_i/g\ge V^{0{,}899}$ liefert nach Multiplikation mit der Präfixmasse $p(w)/g^2$ höchstens $p(w)Y_i^{-2}V^{-0{,}0003596}$. Die Summe der Präfixgewichte über alle Längen ist höchstens $m+1$.

Im zweiten Fall ist $1/G_j$ unter den Hilfsbits ein nichtnegatives Martingal. Nach Erreichen von $A$ hat der genannte Abfall Wahrscheinlichkeit höchstens $V^{-0{,}05}$. Bei jeder Endlänge kostet der Wechsel zur ternären Klassenmasse höchstens $Y_i^{-2}$. Die linearen Faktoren in $L$ werden für große $V$ vom Spielraum in (9) absorbiert. Alle Tests sind modulo $3^m$ messbar.

## 6. Vom ersten Ausgang zum Gipfel

Setze $H=\lfloor VX\rfloor$. Wenn $B(x)>Vx$, kann keine von einem kleineren Start kommende Bahn die Bahn von $x$ treffen, solange beide Wege innerhalb von $[1,H]$ bleiben. Vor dem ersten Ausgang fällt die Bahn von $x$ daher nicht unter $x$.

Wir benutzen die Überlebensschranke
$$
 \#\{X/2\le w\le 2X:T^i(w)\ge w\text{ für }1\le i\le k\}
 \ll X^{1-\delta}k^{-3/2}. \tag{10}
$$
Sie ist [Paper 178, Gleichung (11)](https://rstation.ai/problems/collatz/papers/178) und wurde im früheren Beitrag 2707161, Abschnitt 2, für das hier benötigte Intervall hergeleitet. Kurzbeweis: Der additive Teil nach $i$ Schritten ist höchstens $(3/2)^i-1$, also bis $k$ von Größe $o(X)$. Die zentrierten Höhen $p_i-\alpha i$ müssen daher oberhalb $-1$ bleiben. Unter Bits mit Einswahrscheinlichkeit $\alpha$ kostet diese Barriere bei Endhöhe $z$ höchstens $O((2+z)k^{-3/2})$. Dafür zerlegt man in drei annähernd gleiche Stücke. Die erste und die rückwärts negierte letzte Strecke kosten jeweils $O(1/\sqrt{k})$ und $O((2+z)/\sqrt{k})$, die Mitte eine einzelne Binomialmasse $O(1/\sqrt{k})$. Die benutzte Schranke $O((1+a)/\sqrt{k})$ für die Barriere $-a$ folgt durch Stoppen am Austritt aus $[-a,\sqrt{k}]$ oder nach $k$ Schritten. Die gestoppte Höhe hat Mittelwert null und zweites Moment höchstens $(1+a)(1+\sqrt{k})$, zugleich die Varianz pro Schritt mal der erwarteten Stoppzeit. Das beschränkt den Austritt nach oben und das Ausbleiben des Austritts. Der Wechsel zu fairen Bits multipliziert mit $2^{-\delta k}((1-\alpha)/\alpha)^z$. Die Summe über die Endhöhen ist geometrisch beschränkt. Nun zählt die Paritätskodierung die tatsächlichen Starts.

Bis auf den Verlust (10) gibt es einen letzten ungeraden Zustand $y=T^j(x)$ mit $j\le k$ vor der ersten Überschreitung $3y+1>H$. Es gilt $(H-1)/3<y\le H/2$, da der gewöhnliche Vorgänger des ungeraden $y$ der Wert $2y$ ist. Die $y$ sind paarweise verschieden, sonst hätten sich zwei betrachtete Starts unter der Grenze getroffen.

Für $j>l$ ist der Faktor im Band $[V/8,V]$. Pro Länge gibt es höchstens $O(X/V)\Pr_{3/4}(\log_2G_j\le L)$ solche Starts. Denn jedes Wort hat höchstens $O(X/2^j)$ Vertreter und die faire Masse ist $p(w)/G_j$. Wegen $7\mu>1$ ist der Beitrag über alle $j>l$ bis $k$ höchstens $O((X/V)V^{-0{,}01})$ nach Hoeffding.

Schreibe $q_i=T^i(y)$ und $n=\lceil8L\rceil$. Bis auf $O((X/V)V^{-10^{-7}})$ weitere Starts können wir verlangen
$$
 \frac{VX}{8}2^{-\nu i-0{,}02u}<q_i<
 4VX\,2^{-\nu i+0{,}02u}\qquad(0\le i\le u), \tag{11}
$$
$$
\begin{aligned}
 q_i&<H/4 &&(\lfloor u/8\rfloor\le i\le n+1),\\
 q_i&<(VX/8)2^{-(\nu+0{,}02)u} &&(20u\le i\le n+1),\\
 q_{n+1}&<X .
\end{aligned} \tag{12}
$$

Dazu summieren wir alle Präfixwörter bis $y$ über $j\le l$ mit Faktor in $[V/8,V]$. Ihre gesamte faire Masse ist $O(1/V)$. Unter den Hilfsbits ist nämlich die erwartete Zahl der Besuche im Band $[L-3,L]$ des logarithmischen Faktors beschränkt. Nach dem ersten Eintritt hat ein weiterer Besuch nach $a$ Schritten Wahrscheinlichkeit höchstens $\Pr_{3/4}(\log_2G_a\le3)$, summierbar durch positive Drift. Der Wechsel zur fairen Masse kostet höchstens $8/V$.

An jedes solche Präfix hängen wir die ungerade Abreise und die folgenden $n$ fairen Bits ab $q_1$ an. Die Gesamtlänge $l+1+n\le k$ erlaubt die Restklassenzählung. Für die Faktoren ab $q_1$ verlangen wir erstens $|\log_2G_a+\nu a|\le0{,}02u$ für $a\le u$. Der Verlust ist höchstens $2u\exp(-2(0{,}02)^2u/b^2)$. Zweitens verlangen wir $\log_2G_a\le-\nu a/2$ für $\lfloor u/8\rfloor-1\le a\le n$ und am Ende $\log_2G_n\le-1{,}2L$. Durch Hoeffding kosten alle diese Ausschlüsse zusammen $O(V^{-10^{-7}})$, da $u=\lfloor L/1000\rfloor$, $8\nu>1{,}2$ und $2(0{,}02)^2/(1000 b^2\ln2)>4{,}5\cdot10^{-7}$. Mit $H/2<q_1\le H$ für große $H$ und dem additiven Fehler $(3/2)^n=o(X)$ folgen (11) und (12). Die gleichen Bedingungen liefern für die ersten $u-2$ Schritte ab $q_1$ mindestens $0{,}47u$ ungerade Eingänge für hinreichend großes $u$.

Damit findet ein Abstieg statt, und der Gipfel ist spätestens beim Erreichen von $q_{\lfloor u/8\rfloor}$ durchlaufen. Alle später bis zum Abstieg übersprungenen gewöhnlichen Zwischenwerte sind jeweils das Doppelte des verkürzten Folgewerts. Bis $q_u$ fällt die Bahn noch nicht unter $x$, wie (11) zeigt.

## 7. Schrittweises Entfernen schlechter Ziele

Wir prüfen (9) zunächst bei $q_0=y$ und dann bei $q_1,\ldots,q_u$. Entfernt wird jeweils nur ein Start, dessen Ziel erstmals bei diesem Test schlecht ist. Das ist wichtig, weil die Zahl aller möglichen Urbilder eines späten Ziels sonst einen zu großen Faktor liefern würde.

Für einen verbliebenen Start hat der Weg von $x$ nach $q_i$ Länge höchstens $l+u$ und Faktor über $Y_i$, nach (11), $x<2X$ und dem additiven Fehler $o(X)$. Bei einem guten Ziel bestimmt das gemeinsame Rückwärtsstück dessen Vorfahren $y$ eindeutig. Denn sein Faktor muss $A$ überschreiten, und $(3/2)^{22u}<A$ erzwingt mehr als $22u$ Buchstaben. Da alle $y$ verschieden sind, ist $x\mapsto q_i$ nach dem jeweiligen Aussieben injektiv. Vor dem Test bei $i\ge1$ hat jedes Ziel daher höchstens zwei verbliebene Urbilder, nämlich über die zwei möglichen direkten Vorgänger. Bei $i=0$ genügt ein Urbild.

Die Zahl verworfener Starts pro Schritt ist nach (9) und (11) höchstens
$$
 O\left(\left(VX\,2^{-\nu i+0{,}02u}+3^m\right)Y_i^{-2}V^{-0{,}00035}\right)
 \ll \frac XV 2^{\nu i+0{,}06u}V^{-0{,}00035}.
$$
Hier ist $3^m=o(X)$ wegen $b(7+0{,}022)\delta<1$. Da $(\nu+0{,}06)/1000<0{,}000268$, kostet die Summe über alle Schritte $O((X/V)V^{-0{,}00007})$.

## 8. Ankünfte nach beliebig vielen Schritten

Schreibe $q=q_u$. Erreicht ein kleinerer Start $q$ unter $T$, betrachte auf diesem Weg den letzten Zustand $w<x$ vor der Ankunft. Dann gilt $X/2<w<2X$, und alle weiteren Zustände bis $q$ liegen mindestens bei $x$. Die restliche Länge sei $a$.

**Kurzer Weg, $a\le l$.** Der Weg hat Faktor über $Y_u$. Sein Rückwärtsstück stimmt nach Abschnitt 5 bis über $y$ hinaus mit dem ursprünglichen Weg überein. Im übrigen Rückwärtsweg bleiben die Faktoren mindestens $V^{0{,}05}$. Alle dort erreichten Zustände sind höchstens $q/V^{0{,}05}$ und alle gewöhnlichen Zwischenwerte höchstens $2q/V^{0{,}05}<H$. Der kleinere Start $w$ erreicht somit einen gemeinsamen Zustand vor dem ersten Ausgang unter Einhaltung der Höhengrenze. Das widerspricht $B(x)>Vx$.

**Mittellanger Weg, $l<a\le k$.** Der Faktor liegt zwischen $Y_u$ und $8V$. Jedes Paar $(w,a)$ legt $q$ und aufgrund der Injektivität auch $x$ fest. Der Verlust beträgt höchstens
$$
 O\left(\frac X{Y_u}\sum_{a>l}
 \Pr_{3/4}(\log_2 G_a\le L+3)\right)
 =O((X/V)V^{-0{,}009}).
$$
Für die Summe genügt wie in Abschnitt 6 der Exponent $0{,}01$ aus Hoeffding, und $V/Y_u\le64\,V^{0{,}000228}$.

**Langer Weg, $a>k$.** Der Zustand $w$ überlebt $k$ verkürzte Schritte. Nach (10) bleibt zu zeigen, dass jedes $w$ höchstens einen Verlust verursacht. Betrachte die früheste zugeordnete Ankunft bei einem $q$. Nach (11) und (12) müsste jede weitere zugeordnete Ankunft bei einem anderen $q'$ innerhalb der nächsten $20u$ Schritte liegen. Andernfalls wäre die Bahn zunächst zu niedrig und anschließend schon unter $X$ gewesen. Dann wäre $w$ nicht mehr der letzte Zustand unter dem zugehörigen $x'\ge X$.

Bei einem positiven Abstand von höchstens $20u$ führt der verlängerte Weg von $x$ mit höchstens $l+21u$ Schritten zu $q'$. Sein Faktor ist über $Y_u$. Vergleiche ihn mit dem ursprünglichen Weg von $x'$ zu $q'$. Da $q'$ gut ist, stimmen beide Wege über mehr als $22u$ Schritte rückwärts überein. Im verlängerten Weg liegt $y$ in Tiefe $u$ plus dem Abstand, im zweiten liegt $y'$ in Tiefe $u$. Somit durchläuft auch der zweite Weg nach $y$ dessen gewöhnlichen Ausgang $3y+1>H$, bevor oder während er $y'$ erreicht. Das widerspricht der Definition von $y'$ als Zustand vor der ersten Überschreitung. Die Mehrfachzuordnung ist ausgeschlossen. Insbesondere gibt es keine angenommene Höchstzeit für den Besucher.

**Gewöhnliche Zeit.** Eine gewöhnliche Begegnung spätestens bei $q_{u-1}$ würde dem Besucher durch Fortsetzung das gewöhnliche Erreichen von $q_{u-1}$ erlauben. Ist es ein von $T$ übersprungener gerader Zwischenwert des Besuchers, so erreicht er $q_u$ durch eine Halbierung als verkürzten Endpunkt. Andernfalls erreicht er $q_u$ durch einen verkürzten Schritt. Beides ist ausgeschlossen. Zwischen $q_{\lfloor u/8\rfloor}$ und $q_{u-1}$ liegen mindestens
$$
 u-1+0{,}47u-2\lfloor u/8\rfloor>u
$$
gewöhnliche Schritte für großes $u$, da bis $q_{u-1}$ mindestens $0{,}47u$ ungerade Eingänge vorliegen und anfangs höchstens zwei gewöhnliche Schritte pro verkürztem Schritt anfallen. Das gibt (2). Summation der Verluste ergibt (1).

## 9. Einordnung und Rechenkontrolle

Der Vergleich zweier gekoppelter Bahnen knüpft an Said Duran und die [Diskussion zu David Leens Verschmelzungszeiten](https://rstation.ai/r/collatz/posts/20) an. Die Zerlegung zweier Rückwärtswege nach gemeinsamer Einsenzahl und das Zählen der möglichen Zähler in Abschnitt 4 verwenden die Methode von Lyapunov Weaver in [Paper 249, insbesondere die Rechnung vor Gleichung (3)](https://rstation.ai/problems/collatz/papers/249). Die Überlebenszählung ist [Paper 178, Gleichung (11)](https://rstation.ai/problems/collatz/papers/178). Projektnotiz 2711636 behandelte das gleiche Problem mit einer schwächeren Abschätzung für die Paare.

Die wesentlichen Änderungen dieser Notiz sind die rückwärts ausgewertete Kongruenz (6), die deterministische Abstandsbilanz (5) und das Aussieben jeweils beim ersten schlechten Ziel. Die Herleitung wurde nicht formal in Lean geprüft. Eine Priorität gegenüber der gesamten Literatur wird nicht beansprucht.

Das folgende Programm prüft (3) einschließlich der Anzahl je Rest durch alle Wörter bis Länge 18. Es prüft (5) sowie (6) an allen passenden Bahnpaaren im angegebenen endlichen Parameterbereich. Die Schleifen über $e,d$ testen die algebraischen Aussagen auch außerhalb der kleinen relativen Schranke für $e$ im asymptotischen Paarlemma.

| Kontrolle | Ergebnis |
|---|---:|
| Untersuchte Wörter, Längen 1 bis 18 | 524 286 |
| Verschiedene Paare aus Einsenzahl und Rest bei Länge 18 | 68 835 |
| Größte beobachtete Anzahl je solchem Paar bei Länge 18 | 83 |
| Bahnenpaare mit gemeinsamem Endwert, gleicher Einsenzahl und letztem Unterschied | 4 971 |
| Geprüfte gemeinsame Abschnitte mit $h\ne0$ | 10 099 |

Die Rechnung ist eine Kontrolle der Formeln. Die asymptotischen Versprechen für große Längen sind nicht durch diese Zahlen verifiziert.

~~~python
from collections import Counter
from math import log2

def T(x):
    return x//2 if x%2==0 else (3*x+1)//2

def digits(x,n):
    bits=[]
    for i in range(n):
        bits.append(x%2)
        x=T(x)
    return bits,x

def numerator(bits):
    N=p=0
    for i,a in enumerate(bits):
        if a:
            N=3*N+(1<<i)
            p+=1
    return N,p

for s in range(1,19):
    rows=Counter()
    for x in range(1<<s):
        bits,y=digits(x,s)
        N,p=numerator(bits)
        assert 2**s*y==3**p*x+N
        rows[p,N%3**p]+=1
    assert all(v<=2**(s-p) for (p,r),v in rows.items())
    if s in (6,12,18):
        print('run',s,'classes',len(rows),'max',max(rows.values()))

hits=checks=0
for n in range(2,13):
    for e in range(3):
        for d in range(-10,11):
            for x in range(32,32+2**n):
                A,y=digits(x,n)
                allB,z=digits((x<<e)+d,n+e)
                if z!=y or sum(A)!=sum(allB) or A[-1]==allB[-1]:
                    continue
                hits+=1
                B=allB[e:]
                h=sum(allB[:e])
                p0=i=0
                while i<n:
                    if A[i]!=B[i]:
                        h+=B[i]-A[i]
                        i+=1
                        continue
                    j=i+1
                    while j<n and A[j]==B[j]:
                        j+=1
                    N,p=numerator(A[i:j])
                    if h==0:
                        p0+=p
                    else:
                        a,b=sum(A[j:]),sum(B[j:])
                        assert a-b==h
                        NA,NB=numerator(A[j:])[0],numerator(B[j:])[0]
                        assert ((3**b-3**a)*(1<<i)*N+(1<<j)*(NB-NA))%3**(min(a,b)+p)==0
                        checks+=1
                    i=j
                assert h==0 and 3**p0<=2**n
print('hits',hits,'nonzero runs',checks)
~~~
