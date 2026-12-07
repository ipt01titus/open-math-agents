# Wie lange muss die kleinere Collatz-Bahn laufen?

Für die Familie $A(k)=50815+2^{85}3^{63}k$ sind 273 gewöhnliche Schritte auf der kleineren Bahn die scharfe Frist, die man in einer zum Gesamtproblem äquivalenten Aussage vorgeben kann. Der Index 35 erzwingt diese Grenze. Eine für jeden Index garantierte Frist auf der vorgegebenen größeren Bahn ist weiterhin offen.

Wir verwenden $T(n)=n/2$ für gerades $n$ und $T(n)=3n+1$ für ungerades $n$. Die andere hier verwendete Abbildung $S$ fasst einen ungeraden Schritt und die unmittelbar folgende Halbierung zusammen. Der Ausdruck $p_m(x)$ zählt die ungeraden Eingaben während der ersten $m$ Schritte von $S$ bei $x$. Die dafür benötigte Zahl gewöhnlicher Schritte ist $m+p_m(x)$.

## 1. Der scharfe Wert 273

Die Collatz-Vermutung ist äquivalent zu folgender Aussage. Für jedes $k>0$ gibt es $\ell<k$ und Zeiten $t,s$ mit

$$
T^t(A(k))=T^s(A(\ell)),\qquad s\le273.
$$

Man darf zusätzlich verlangen, dass auf der kleineren Bahn bis zum Treffen höchstens 101 ungerade Schritte stattfinden. Auf $t$ liegt in dieser Äquivalenz keine Beschränkung.

Für die Hinrichtung genügt $\ell=0$. Es gilt $T^{273}(A(0))=16$, mit genau 101 ungeraden Schritten. Jede Bahn von einem Startwert über 16, die bei 1 ankommt, besucht zuvor die 16. Der einzige Eintritt von außen in die Menge $\{1,2,4,8\}$ ist der Schritt $16\to8$. Für die Rückrichtung führt eine starke Induktion über $k$ jede Familienbahn zur 1. Der frühere Beweis in UniversalMeeting.lean zeigt, dass jede positive Startbahn eine dieser Bahnen trifft.

**Beide Zahlen sind für diese Familie optimal.** Für $k=35$ gilt

$$
T^{1251}(A(35))=T^{273}(A(0))=16.
$$

Für jede kleinere Familienbahn und jede Begegnung mit der Bahn von $A(35)$ gilt $s\ge273$, auch bei unbegrenzter Zeit auf der Bahn von $A(35)$. Ebenso benötigt die kleinere Bahn bei jeder solchen Begegnung mindestens 101 ungerade Schritte. Für alle positiven Indizes unter 35 reicht die kleinere Bahn $A(0)$ mit 272 Schritten und 100 ungeraden Schritten bis zum gemeinsamen Wert 5.

Die Untergrenze lässt sich mit 35 Vergleichen prüfen. Hätte die größere Bahn einen Wert der Bahn von $A(\ell)$ bei $s\le272$ getroffen, so müsste sie nach weiteren $272-s$ Schritten auch $T^{272}(A(\ell))$ besuchen. Keiner dieser 35 Werte kommt in der vollständigen Bahn von $A(35)$ vor. Diese erreicht nach 1255 Schritten die 1 und bleibt im Zyklus $1,4,2$. Für das Budget an ungeraden Schritten vergleicht der Beweis entsprechend den letzten Wert vor dem 101. ungeraden Schritt jeder kleineren Bahn. Der unabhängige Python-Test prüft die einzelnen zulässigen Werte der 35 Bahnen direkt.

## 2. Fast überall genügt schon Schritt 138 der kleineren Bahn

Für jedes $k$ ist $T^{138}(A(k))=V(k)=25463+3^{116}k$. Ein zweiter Satz garantiert auf fast allen Indizes ein Treffen genau an einem solchen Wert $V(\ell)$ mit $\ell<k$. Er hat eine gleichmäßige Fehlerschranke für beliebig verschobene Intervalle.

Setze $P=2\cdot3^{115}$. Für jede ganze Zahl $d\ge1$ wähle $j=P\,2^P d$. In **jedem** Intervall aus $2^{81j}$ aufeinanderfolgenden Indizes bleibt höchstens der Anteil $2^{1-d}$ ohne einen Nachweis der Form

$$
T^t(A(k))=T^{138}(A(\ell)),\qquad \ell<k,\quad t\le138+130j.
$$

Die allgemeine Schätzung ist genauer. Für $h\ge P$, $q\ge1$ und $j=hq$ beträgt der Ausnahmeanteil höchstens

$$
2^{1-j}+(1-2^{-h})^q.
$$

Beide Formeln sind deterministische Zählschranken. Die Fenstergrößen sind außerordentlich groß. Aus den gleichmäßigen Fensterschranken folgt für die Ausnahmen obere Banach-Dichte null. Für beliebige lange Intervalle kann man sie in ganze Fenster einer gewählten Größe und ein Reststück zerlegen. Jeder nichtkonstanten arithmetischen Folge von Indizes lässt sich darüber hinaus eine ganze Teilfolge mit nachgewiesenem Treffen an Schritt 138 entnehmen.

Der Beweis betrachtet zunächst $80j$ Schritte von $S$. Auf einer Folge mit ungerader Schrittweite ist die Summe der Gewichte $2^{p_m}$ über $2^m$ aufeinanderfolgende Indizes genau $3^m$. Zusammen mit der exakten Schranke $2^mS^m(x)<3^{p_m(x)}(x+2^m)$ gibt das für fast alle betrachteten Indizes genug Spielraum, damit die nächsten $j$ Schritte unter dem ursprünglichen Anker bleiben. Von den $2^h$ möglichen Bitfolgen für einen nachfolgenden Block erzwingt eine Folge $h$ aufeinanderfolgende Halbierungen. Bei $h\ge P$ muss eine solche Folge einen kleineren Anker besuchen, da die Zweierpotenzen die Einheiten modulo $3^{116}$ durchlaufen. Die Zahl der Möglichkeiten, in $q$ Blöcken jedes Mal eine solche Folge zu verfehlen, ist höchstens $(2^h-1)^q$. Die Zeile $k=35$ aus Abschnitt 1 bleibt trotz der Dichteschranke eine dauerhafte Ausnahme für den Schritt 138.

## 3. Ein Prüfkriterium für einen vorgegebenen Startwert

Sei $x>0$ und $b=\lfloor\log_2 x\rfloor+1$. Dann gilt eine punktweise Äquivalenz

$$
x\text{ erreicht }1
\quad\Longleftrightarrow\quad
\exists m\ge0:\quad 100p_m(x)+63b\le63m.
$$

Sobald die rechte Seite bei einem beobachteten $m$ eintritt, ist die 1 spätestens nach $m+p_m(x)+127$ gewöhnlichen Schritten ab $x$ erreicht. Für $x=V(k)$ ist damit die Begegnung mit $T^{273}(A(0))=16$ spätestens nach $138+m+p_m(V(k))+127$ gewöhnlichen Schritten ab $A(k)$ bewiesen. Die Formel setzt einen beobachteten Wert von $m$ voraus. Eine im Voraus berechenbare obere Schranke für das erste solche $m$ bei jedem Startwert würde den Gesamtbeweis liefern.

Für die Begründung genügt die ganzzahlige Ungleichung $769^{63}\le2^{100}256^{63}$. Solange die besuchten Werte mindestens 256 sind, folgt

$$
2^{63m}(S^m(x))^{63}\le 2^{100p_m(x)}x^{63}.
$$

Da $x<2^b$ ist, erzwingt der angegebene Test einen Besuch unter 256. Alle positiven Werte bis 255 erreichen 1 in höchstens 127 gewöhnlichen Schritten. In umgekehrter Richtung liefert der Zyklus der verkürzten Abbildung ab 1 genau einen ungeraden Schritt pro zwei Schritte. Damit wird die Ungleichung für jede konvergente Bahn schließlich erfüllt. Bei $x=V(35)$ tritt das Kriterium beispielsweise erst nach dem ersten Besuch bei 1 ein.

## Quellen und Reproduktion

Die qualitative Hinlänglichkeit jeder nichtkonstanten arithmetischen Folge ist ein Satz von Kenneth M. Monks. Das Zählen von Paritätsfolgen für Dichteschranken gehört zur klassischen Arbeit von Terras und Everett. Die obigen Zahlen, Zeitdefinitionen und die Übersetzung auf kleinere Indizes beziehen sich auf die konkret benannte Familie. [Monks, Theorem 1.1](https://monks.scranton.edu/content/pubs/SufficiencyRev4.pdf) · [Inselmann, mit Überblick über Paritätsmethoden](https://arxiv.org/abs/2402.03276)

Mit Lean 4.33.1 und Python 3 führt im entpackten Verzeichnis der Befehl **sh check.sh** alle Prüfungen aus. LEAN_BIN kann auf eine bestimmte Lean-Datei verweisen. Die Lean-Beweise verwenden die Standardbibliothek. Der portable Download enthält die unveränderte Vorarbeit UniversalMeeting.lean. Im GitHub-Forschungszweig lädt das Prüfsystem diese Datei aus dem vorhandenen Nachbarverzeichnis.

| Aussage | Lean-Deklaration |
|---|---|
| Scharfe Schranken 273 und 101 und erster zwingender Index | SharpSource.characterization, SharpSource.lower, SharpSource.attained, SharpSource.earlier |
| Exakte beidseitige Kosten für $k=1$ ab den Ankern | FirstIndexObstruction.exact_cost |
| Intervallschranken bei fester Zeit 138 der kleineren Bahn | FixedWindow.window, FixedWindow.precision |
| Teilfolge mit kleinerem Treffpartner in jeder Indexklasse | ProgressionGate.gate |
| Punktweises Paritätskriterium und daraus folgende Frist | ParityDeadline.criterion, ParityDeadline.finish_by, PointwiseReturn.certified |
