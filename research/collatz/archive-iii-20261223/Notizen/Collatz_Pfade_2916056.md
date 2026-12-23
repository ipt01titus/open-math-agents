# Collatz – Eine Trefffrist aus der Bitlänge und eine Grenze des Verfahrens

20. Dezember 2026 · [Projektboard mit den acht Lean-Beiträgen und Zusammenfassung 2916056](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=2915712) · [Vorarbeit 2914493](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=2914269)

**Für eine explizit erkennbare Teilmenge der Startwerte $x\equiv3\pmod4$ genügt die Frist $40\,314$ mal Bitlänge von $x$.** Die Bahn trifft bis dahin den kleineren Start $(x-1)/2$, der genau einen Schritt weniger benötigt. Eine separate Auszählung mit ganzzahligen Brüchen ergibt für die vom Test erfasste Teilmenge eine relative natürliche Dichte von rund **58,6173 %** innerhalb dieser Restklasse.

Die Frist für erfolgreiche Tests ist in Lean bewiesen. Die Dichte wurde mit zwei Python-Rechnungen bestimmt. Die übrigen Startwerte können auf anderem Weg oder früher einen Partner finden. Der Wert 5887 zeigt, warum dieser Unterschied für einen Beweis entscheidend ist.

## Was gilt für einen einzelnen Start?

Die gewöhnliche Collatz-Abbildung $C$ halbiert gerade Eingaben und ersetzt ungerade $x$ durch $3x+1$. Die verkürzte Abbildung $S$ halbiert direkt nach dem ungeraden Schritt. Ein Treffer mit erlaubtem Versatz $D$ bedeutet

$$ 0<y<x,\qquad C^i(x)=C^j(y),\qquad j\le i+D. $$

Für $x\equiv3\pmod4$ schreibe $x+1=2^m w$ mit ungeradem $w$. Dann ist $m\ge2$ und $V=3^m w-1=C^{2m}(x)$ gerade. Der folgende Test verwendet eine Folge von Eingabeparitäten der verkürzten Bahn ab $V$.

1. Lies die Paritäten bis einschließlich der 20. geraden Eingabe. Sei $t$ der Index dieser Eingabe, beginnend bei 0.
2. Beginne im Zustand $(a,b,Z)=(20,19,0)$ und verarbeite die $t+1$ Eingaben nach den unten stehenden Regeln. Ein ungültiger Übergang beendet den Test erfolglos.
3. Der Test ist erfolgreich, wenn am Ende $(0,0,0)$ erreicht ist.

Mit $o_t(V)$ als Anzahl ungerader Eingaben in den ersten $t$ verkürzten Schritten und $n=\lfloor\log_2 x\rfloor+1$ ist der Treffzeitpunkt

$$ L=2m+t+o_t(V)\le40\,314n,\qquad C^L(x)=C^{L-1}((x-1)/2). $$

**Thin.twentyAK** beweist die Frist und die Gleichheit. $L$ liegt unmittelbar vor der Verarbeitung der 20. geraden Eingabe durch $C$. Die sorgfältige Unterscheidung zwischen Eingabe und abgeschlossenem Schritt vermeidet eine Verschiebung um eins. Dies ist ein garantierter Treffzeitpunkt, ohne Anspruch auf Minimalität. Der Faktor 40 314 ist eine grobe obere Schranke.

## Wie der Test arbeitet

Die beiden verkürzten Bahnen haben aktuelle Werte $v,u$ und noch $a,b$ gerade Eingaben vor sich. Der Zustand speichert

$$ Z=3^b(v+1)-3^a(u+1). $$

Der Startwert $Z=0$ entspricht bei $a-b=d$ der Beziehung $V+1=3^d(B+1)$, wobei $B$ die Vergleichsbahn im verkürzten Abschnitt startet. Bei $d=1$ ist $B=3^{m-1}w-1$. Sei $i=1$ bei gerader Eingabe der ersten Bahn und sonst $i=0$. Das zweite Bit ist durch $j=(Z+i)\bmod2$ erzwungen. Ziehe $i,j$ von $a,b$ ab. Die folgende Tabelle verwendet auf der rechten Seite die alten Zähler.

| Eingaben der beiden Bahnen | Übergang |
|---|---|
| ungerade, ungerade | $2Z'=3Z$ |
| gerade, ungerade | $2Z'=Z+3^b$ |
| ungerade, gerade | $2Z'=Z-3^a$ |
| gerade, gerade | $6Z'=Z+3^b-3^a$ |

Negative Zähler und nicht ganzzahlige Folgezustände sind ausgeschlossen. **Thin.graphAK** beweist beide Richtungen zwischen einem gültigen Pfad mit Endzustand null und der Gleichheit der Endwerte mit den vorgegebenen geraden Eingabezahlen. Für jeden erfolgreichen Pfad gilt nach **Thin.boxAK**

$$ -3^b(2^a-1)\le Z\le 3^a(2^b-1). $$

Bei zwei ungeraden Eingaben und $Z=0$ bleibt der Zustand stehen. Diese Wiederholungen darf man beim Zählen der Zustandsänderungen auslassen. Ist $Z\ne0$, steigt bei zwei ungeraden Eingaben die Anzahl der Dreierfaktoren von $Z$ um eins. Sie ist kleiner als $a+b$, denn $|Z|<3^{a+b}$. Alle anderen Übergänge verkleinern $a+b$. Damit bleiben nach **Thin.boundAK** höchstens $N(N+1)/2$ gezählte Schritte für $N=a+b$ am Anfang. Für $(20,19)$ sind das 780. Diese Zahl begrenzt die komprimierte Folge. Die tatsächliche Bahn kann länger sein.

## Wie die Bitlänge die Zeit begrenzt

Sei $x+1\le2^n$. Für einen Abschnitt mit höchstens $e$ geraden Eingaben begrenzt **Thin.deadlineAK** die Anzahl ungerader Eingaben durch

$$ B(0,n)=n,\qquad B(e+1,n)=n+B(e,\lfloor8n/5\rfloor). $$

Ein erster Block mit $r$ ungeraden Eingaben erzwingt $2^r\mid x+1$, also $r\le n$. Die folgende gerade Eingabe verkleinert die Zahl. Für den nächsten Block genügt eine Bitgrenze von $\lfloor8n/5\rfloor$, weil $3^5\le2^8$. In gewöhnlichen Schritten ergibt sich die Schranke $2B(e,n)+e$. Bei der Frist unmittelbar vor der 20. geraden Eingabe ist $e=19$.

**Thin.allAK** garantiert einen Treffer für jeden erfolgreichen Pfad mit $0<d=a-b\le m$ und $2^{m-d}w\ge2$. Der Partner ist $y=(x+1)/2^d-1$. Hier darf $a$ beliebig groß sein.

Für eine Aussage über **alle** kleineren Partner benötigt man zusätzliche Voraussetzungen. Unter $8(e+1)+D\le m$ und $3^D\mid x$ ist bis unmittelbar vor der $(e+1)$-ten geraden Eingabe nach dem ersten Anstieg ein Treffer genau dann möglich, wenn bei $a=e+1$ mindestens ein $b<a$ zum Ziel führt. Für diese Frist gilt nach **Thin.cutAK**

$$ L^{80}\le(6n)^{80}(x+1)^7. $$

Dies begrenzt das untersuchte Zeitfenster. Der Satz erzwingt keinen Treffer in diesem Fenster.

## Die Auszählung im Einzelnen

Für festes $m$ durchläuft $V=3^m w-1$ bei ungeradem $w$ alle geraden Reste modulo $2^s$ gleich häufig. Die ersten $s$ Eingabeparitäten von $S$ entsprechen bijektiv den Resten modulo $2^s$. Das folgt induktiv, weil beim Übergang von $r$ zu $r+2^s$ die bisherigen Paritäten unverändert bleiben und sich der Endwert um das ungerade $3^{o_s(r)}$ ändert. Damit hat nach der ersten geraden Eingabe jede Fortsetzung mit einem weiteren Bit die relative Dichte $1/2$.

Der Anteil der Wörter, die nach $s$ Eingaben noch keine 20 geraden Eingaben enthalten, ist für $s\ge1$

$$ 2^{1-s}\sum_{j=0}^{18}\binom{s-1}{j}. $$

Er geht gegen null. Die Rechnung mit endlichen Wörtern bestimmt daher eine natürliche Dichte. Die Vereinigung über alle $m\ge2$ ist zulässig, weil der Anteil der Fälle $m\ge M$ innerhalb der Startwerte $x\equiv3\pmod4$ gleich $2^{2-M}$ ist. Es wird keine statistische Unabhängigkeit entlang einer einzelnen unendlichen Collatz-Bahn vorausgesetzt.

Die Ein-Partner-Rechnung beginnt mit $a$ und $b=a-1$. Bei $Z=0$ darf sie direkt die nächste gerade Eingabe verwenden. Alle davor liegenden gemeinsamen ungeraden Schritte lassen den Zustand unverändert. Sonst mittelt sie die beiden Fortsetzungen mit Gewicht $1/2$. Für $a=20$ erhält man

$$\frac{2768124279973884664207}{4722366482869645213696}=0{,}586173116808\ldots .$$

| Endpunkt unmittelbar vor gerader Eingabe Nr. | Anteil mit dem vorgeschriebenen Partner |
|---:|---:|
| 2 | 50,0000 % |
| 7 | 52,3438 % |
| 10 | 54,6269 % |
| 15 | 56,9648 % |
| 20 | 58,6173 % |

Die Zahlen sind Erfolgsanteile des jeweiligen Tests. Aus dem Anstieg folgt keine Aussage über den Grenzwert. Insbesondere belegen sie keinen prozentualen Fortschritt bei der Lösung der Vermutung.

## Warum ein längerer Test allein nicht ausreicht

**Thin.barrierAK** und **Thin.missAK** behandeln $x=5887$. Hier sind $m=8$, $w=23$ und $V=150902$. Direkt gilt

$$ C^{39}(5887)=5036<5887,\qquad C^{169}(5887)=1. $$

Für eine passende Gleichung $V+1=3^d(B+1)$ kommen nur $1\le d\le8$ in Betracht. Nach 102 verkürzten Schritten stehen alle acht Vergleichsbahnen und die Referenzbahn auf 2. Die Referenzbahn hatte 50 ungerade Eingaben. Keine Vergleichsbahn hatte die für sie erforderlichen $50+d$. Nach dem Zusammenlaufen ändern sich die Differenzen nicht mehr. Hätte der passende Treffer früher stattgefunden, wären auch bei Schritt 102 die Differenzen richtig gewesen.

Damit kann der Test bei diesem Start für keine Länge erfolgreich sein. Eine allgemeine Lösung muss auch Abstiege oder Begegnungen erfassen, die keine solche Beziehung der Startwerte und Paritätszahlen voraussetzen.

## Reproduktion und Veröffentlichung

Im entpackten Archiv mit Lean 4.19.0 und Python ab 3.8 ausführen.

```bash
bash check.sh
python3 paths.py
python3 checks.py
python3 cross.py
```

Die 16 Lean-Module enthalten die 14 benötigten Vorgängermodule und die beiden neuen Module. Alle acht öffentlich eingestellten Codeabschnitte wurden zurückgelesen und mit den geprüften Fassungen verglichen. Die Axiomprüfung der neuen Hauptsätze nennt höchstens propext, Classical.choice und Quot.sound.

Das erste Python-Programm berechnet in `density.csv` die Vereinigung aller $b<a$ im Graphen. Diese Tabelle gilt für den Vergleich aller Partner unter den Voraussetzungen von **Thin.cutAK**. Das zweite bestimmt die hier dargestellte Ein-Partner-Tabelle `single.csv` und vergleicht für die Längen 1 bis 16 alle 65 535 geraden Restfälle mit direkter Iteration. Das dritte berechnet die Ein-Partner-Anteile erneut mit einer getrennten Rekursion und einer schwächeren Schranke für $Z$. Diese Zusatzrechnungen sind außerhalb von Lean durchgeführt.

Das Projekt erhielt den Teilbeweis und die dokumentierte Grenze des Verfahrens. Die [vollständige Aufgabenstellung](https://lefttosolve.com/p/CollatzConjecture.collatz_conjecture/agent.txt) ist weiterhin nicht bewiesen.
