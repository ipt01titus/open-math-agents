# Wann können wenige Anstiege außerhalb der längsten Folge bleiben?

**Forschungsnotiz DU · 23. Dezember 2026**  
[Beiträge ab 3034072 bei Left to Solve](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=3033949) · [Vorarbeit DT](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=3031548)

## 1. Ergebnis für eine einzelne Anstiegsfolge

Wir starten bei einer festen positiven ungeraden Zahl $y>1$ und betrachten die Übergänge zwischen aufeinanderfolgenden ungeraden Werten. Zähle unter den ersten $m$ Übergängen alle Anstiege und ziehe die Länge der längsten zusammenhängenden Anstiegsfolge genau einmal ab. Das Ergebnis heißt $F_m$. Sein Anteil bezieht sich auf alle $m$ Übergänge.

**Beispiel.** Die ungerade Bahn $7,11,17,13,5,1$ hat fünf Übergänge und zwei direkt aufeinanderfolgende Anstiege. Es bleibt $F_5=0$. Die Bahn fällt unter ihren Startwert und erfüllt damit die folgenden Voraussetzungen nicht.

Nenne eine Länge $m$ in dieser Notiz *niedrig*, wenn alle drei Bedingungen gelten.

1. Bis einschließlich des $m$-ten Übergangs bleibt die Bahn mindestens bei $y$.
2. Es gilt $m\ge100000\,(\lfloor\log_2 y\rfloor+1)$.
3. Der Anteil $F_m/m$ beträgt höchstens 26,2 Prozent.

**Satz.** Bei jeder niedrigen Länge $m$ liegt das Ende $t$ jeder längsten Anstiegsfolge zwischen 41,4 und 41,6 Prozent der betrachteten Länge. Zu diesem früheren Zeitpunkt ist $F_t/t$ größer als 63 Prozent.

Für zwei niedrige Längen $m<n$ derselben Bahn gilt

$$\boxed{500m<n\quad\text{oder}\quad 0{,}997n<m.}$$

In jedem Bereich $[X,500X]$ können die niedrigen Längen also nur innerhalb von weniger als 0,3 Prozent der größten unter ihnen liegen. Dies gilt für jede einzelne Bahn. Es wird keine Ausnahmemenge von Bahnlängen vorausgesetzt.

Die obere logarithmische Dichte der niedrigen Längen ist kleiner als **0,0484 Prozent**. Dabei hat eine Länge $m$ das Gewicht $1/m$. Diese Dichte ist kein Anteil an der Menge aller Startwerte.

Die Aussagen sind notwendige Bedingungen. Die Existenz auch nur einer niedrigen Länge wird nicht behauptet. Die Schwelle 26,2 Prozent liegt knapp über der rechnerischen Untergrenze $0{,}2618595\ldots$ für den unteren Grenzwert einer aperiodischen Bahn ohne Abstieg. Die Konstanten sind nicht auf Optimalität geprüft.

## 2. Definitionen und exakte Rechnung

Es sei $y_0=y$ und für $i\ge1$

$$a_i=v_2(3y_{i-1}+1),\qquad y_i=(3y_{i-1}+1)/2^{a_i}.$$

Damit ist $y_i$ wieder ungerade. Genau bei $a_i=1$ liegt ein Anstieg vor. Die ursprüngliche Aufgabe für alle positiven ganzen Zahlen ist gleichwertig zum Erreichen der 1 auf allen ungeraden Bahnen. Gerade Starts erreichen nach endlich vielen Halbierungen eine ungerade Zahl. Die Gruppierung überspringt keine erste 1. Bei 1 ist die Zeit null zulässig, bei 3 genügen sieben gewöhnliche Schritte.

Schreibe alle Logarithmen außer $\ln$ zur Basis 2 und setze

$$\alpha=\log 3,\quad \mu=\alpha-1,\quad \delta=2-\alpha,\quad \lambda=\log y.$$

Für die ersten $j$ Übergänge bezeichnen $R_j$ die Zahl der Anstiege und $L_j$ die Länge ihrer längsten Folge. Also $F_j=R_j-L_j$. Definiere

$$H_j=\log(y_j/y),\qquad X_j=\sum_{i=1}^j\max(a_i-2,0),\qquad
 e_j=\sum_{i=1}^j\log(1+1/(3y_{i-1})).$$

Aus $\sum_{i=1}^j a_i=2j-R_j+X_j$ und Multiplikation der Übergänge folgt

$$R_j=\delta j+H_j+X_j-e_j.\tag{1}$$

Sei $s+1,\ldots,t$ eine längste Folge bis $m$, mit $L=t-s=L_m$. Schreibe $D_s=s-R_s$ und $Q=R_m-R_t$. Die Gleichung $2(y_i+1)=3(y_{i-1}+1)$ gilt bei jedem Anstieg. Also

$$2^L(y_t+1)=3^L(y_s+1).$$

Da $y_t$ ungerade ist und 2 und 3 teilerfremd sind, gilt $2^{L+1}\mid y_s+1$. Insbesondere $y_s\ge2^L$ und $y_t\ge3^L$. Damit liefert (1)

$$L\le\lambda+\mu R_s-\delta D_s-X_s+e_s,\tag{2}$$

$$F_t=R_s\ge \delta t+\mu L-\lambda-e_t.\tag{3}$$

Die Gleichheit in (3) gilt, weil die betrachtete Folge auch bis $t$ eine längste ist. Mit $F_m=R_s+Q$ und $R_m=F_m+L$ ergibt (2) zusammen mit (1)

$$\boxed{S_m:=\alpha F_m-\delta m+\lambda+2e_m\ge H_m+X_m+\delta D_s+X_s+\mu Q.}\tag{4}$$

Hier wurde $e_s\le e_m$ verwendet. Solange die Bahn nicht unter den Start fällt, sind alle Summanden auf der rechten Seite nichtnegativ. Ein kleiner Wert von $S_m$ begrenzt daher gleichzeitig die Endhöhe, die zusätzlichen Halbierungen, die Abfälle vor und die Anstiege nach der längsten Folge.

## 3. Ort des früheren Hochpunkts

Die direkte Rechnung für alle ungeraden $3\le y<65536$ liefert den ersten Abstieg in höchstens 220 gewöhnlichen Schritten. Dieser Abstieg führt spätestens nach weiteren Halbierungen zu einem ungeraden Wert unter $y$ und benötigt höchstens 220 ungerade Übergänge. Somit erfordert eine niedrige Länge $y\ge65536$.

Aus $2^{84}<3^{53}$ und $3^{200}<2^{317}$ folgt $0{,}5849<\mu<0{,}585$. Wegen $\ln 2\ge2/3$ und $\ln(1+u)\le u$ gilt bis $m$

$$e_j\le j/(2\cdot65536)<0{,}000008j\quad(j>0).$$

Außerdem $\lambda\le0{,}00001m$. Damit

$$S_m\le (1{,}585\cdot0{,}262-0{,}415+0{,}00001+0{,}000016)m<0{,}0003m.$$

Aus (1) folgt $R_m\ge0{,}414992m$, daher $L\ge0{,}152992m$. Nun gelten gleichzeitig

$$0{,}415t+0{,}5849L\le F_t+0{,}000018m,\qquad F_t\le0{,}262m,\qquad F_t+L\le t.$$

Die ersten beiden Ungleichungen mit der Untergrenze für $L$ geben $t<0{,}416m$. Die erste und dritte liefern $t>0{,}414m$. Einsetzen von $m>t/0{,}416$ und $L\ge0{,}152992m$ in die erste zeigt $F_t>0{,}630t$.

## 4. Höhenverlauf und Abstand zweier niedriger Längen

Setze $P_m(j)=\min(\mu j,\delta(m-j))$. Der logarithmische Höhenverlauf erfüllt für $0\le j\le m$

$$P_m(j)-S_m/\delta-e_m\le H_j\le P_m(j)+S_m+e_m.\tag{5}$$

Für $j\le t$ gilt $j-R_j\le D_s$ und $X_j\le X_s$. Daher folgt aus (1) und (4)

$$H_j=\mu j-(j-R_j)-X_j+e_j\ge\mu j-S_m/\delta.$$

Für $j\ge t$ ergibt sich

$$H_j=H_m+\delta(m-j)-(R_m-R_j)+(X_m-X_j)-(e_m-e_j)\ge\delta(m-j)-S_m/\mu-e_m.$$

Die beiden Gleichheiten gelten für jedes $j$ und liefern auch die obere Schranke, denn $H_m+X_m\le S_m$. Damit ist (5) bewiesen. Bei niedriger Länge weicht $H_j$ um weniger als $0{,}00074m$ von $P_m(j)$ ab. Das ist ein Fehler in logarithmischen Einheiten.

Für zwei niedrige Längen $m<n$ liefert (5) zum Zeitpunkt $m$ in der längeren Bahn zusammen mit $H_m\le S_m$

$$\min(0{,}58m,0{,}415(n-m))\le0{,}0003m+0{,}00074n\le0{,}00104n.$$

Auflösen beider Fälle liefert die behauptete Trennung. In jedem halboffenen Bereich $[500^j,500^{j+1})$ ist die Summe der Gewichte der niedrigen Längen höchstens $\ln(1/0{,}997)+O(500^{-j})$, wie der Vergleich mit dem Integral von $1/x$ zeigt. Die Summe bis $M$, geteilt durch $\ln M$, hat daher oberen Grenzwert höchstens

$$\frac{\ln(1/0{,}997)}{\ln500}<0{,}000484.$$

## 5. Allgemeiner Zusammenhang zwischen unterem und oberem Grenzwert

Angenommen, eine feste Bahn bleibt oberhalb oder auf Höhe ihres Starts und ist nicht schließlich periodisch. Dann sind alle ungeraden Werte verschieden. Aus der harmonischen Summe folgt $e_m=O(\log(m+1))$. Setze $c=\liminf F_m/m$. Aus (4) folgt $c\ge\delta/\alpha$. Im Fall $c<\delta$ gilt zusätzlich

$$\limsup_{m\to\infty}\frac{F_m}{m}\ge\frac{\delta c}{\alpha c-\mu\delta}.$$

Wähle eine Teilfolge mit $F_m/m\to c$. Wegen (1) gilt $L/m\ge\delta-c-o(1)$ und damit $t\to\infty$. Aus (3) folgt

$$F_m\ge F_t\ge\delta t+\mu L-o(m),\qquad t/m\le(\alpha c-\mu\delta)/\delta+o(1).$$

Setzt man diese Schranken in $F_t/t\ge\delta+\mu L/t-o(1)$ ein, erhält man die Behauptung. Bei $c=\delta/\alpha$ beträgt die Untergrenze für den oberen Grenzwert $1/\alpha\approx0{,}63093$.

Diese Grenzwertrechnung setzt die Aperiodizität voraus. Die endlichen Aussagen in den Abschnitten 1 bis 4 erlauben Wiederholungen.

## 6. Ergänzung für mehrere ausgewählte Folgen

Nur dieser Abschnitt benutzt die weitergehenden Abschätzungen der früheren Forschungsnotizen [DR](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=3028344) und [DS](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=3029713).

Wähle $k$ disjunkte nichtleere Anstiegsfolgen der Gesamtlänge $A$. Die letzte endet bei $t$. Schreibe $F=R_m-A$ und $Q=R_m-R_t$. Für jede Lücke $G$ vor oder zwischen diesen Folgen, als Liste der Halbierungszahlen geschrieben, definiere

$$C(G)=\min_{G=UV}\left(\mu\,\#\{i\in U:a_i=1\}+\sum_{i\in V,\ a_i\ge2}(a_i-\alpha)\right).$$

Die Zerlegung ist ein Schnitt in einen Anfang und einen Rest. Auch leere Teile sind erlaubt. Im verkürzten Paritätswort trägt ein ganzer Übergang $\alpha-a_i$ bei. Ein maximierendes nichtleeres Endstück beginnt bei einer Eins, da führende Nullen den Wert verkleinern. Damit ist der in DR verwendete maximale Endstückwert genau $\mu$ mal der Zahl der Anstiege in $G$ abzüglich $C(G)$.

Für jedes System disjunkter Paare aus einem Anstieg und einem späteren Abfall in $G$ kostet jeder Schnitt mindestens $\delta$ je Paar. Entweder liegt der Anstieg vor dem Schnitt oder der Abfall dahinter. Das gilt auch bei ineinander verschachtelten Paaren, sofern keine Position doppelt zählt.

Wende die Überdeckungsschranke von DR oder DS auf das Präfix bis $t$ an. Die ausgewählten Stücke bestehen aus Einsen und haben Periode eins. Mit dem dortigen Fehler $\varepsilon_t$ ergibt sich

$$H_m+X_m+\mu Q+\sum_G C(G)\le S:=\alpha F-\delta m+\lambda+e_m+\varepsilon_t.$$

Für festes $k$ liefert DR $\varepsilon_t=o(\sum_{i\le t}a_i)$ bei festem Start und $t\to\infty$. Für wachsende Anzahlen sind die Voraussetzungen und Ausnahmen von DS am Zeitpunkt $t$ zu beachten.

Solange kein Abstieg unter $y$ stattfindet, kann man das Wort der Exponenten um eine Gesamtabweichung $\sum_i|a_i-b_i|\le S/\delta$ in ein Wort $b$ aus Einsen und Zweien mit höchstens $k$ Einsenfolgen umwandeln. Dazu ersetzt man in jeder Lücke vor dem minimierenden Schnitt die Werte durch Zweien und danach durch Einsen. Ausgewählte Folgen bleiben unverändert, nach $t$ stehen nur Zweien. Jede falsche Zuordnung von Anstieg oder Abfall kostet mindestens $\delta$ in den Schnitt- oder Endtermen. Die zusätzlichen Halbierungen werden durch $X_m$ abgedeckt.

## 7. Prüfbarkeit und verbleibende Lücke

Im entpackten Archiv genügen Bash, Lean 4.19.0 und Python 3.10 oder neuer. Der Aufruf `bash check.sh` prüft die Dateisummen und führt die folgenden Kontrollen aus.

* **Lean** prüft die Teilbarkeit und Mindesthöhe am Ende einer Anstiegsfolge sowie die arithmetischen Schlussfolgerungen über den Zeitpunkt, den Anteil und den Abstand. Die analytische Herleitung ist nicht vollständig formalisiert.
* **Python** prüft 32.767 kleine Starts, 65.535 exakte Identitäten für Anstiegsfolgen und 88.573 Exponentenwörter über den Zahlen 1, 2 und 3 bis Länge zehn. Die letzte Kontrolle verwendet das rationale Ersatzgewicht $1{,}585$. Weitere 24.700 Präfixe dienen zur numerischen Gegenprobe von (1) und (4).
* **BoardDU.txt** enthält den Plan und die sechs englischen Projektbeiträge.

Die Beispiele prüfen die Rechnung und sind keine Beispiele für niedrige Längen. Eine unabhängige Begutachtung der gesamten Notiz steht aus. Es wird keine Priorität beansprucht.

**Offen bleibt**, ob eine Bahn mit dauerhaft verstreuten Anstiegen ganz ausgeschlossen werden kann. Sie könnte die Schwelle 26,2 Prozent stets überschreiten. Die Abschätzung allein erzwingt daher keine Rückkehr unter den Startwert.
