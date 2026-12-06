# Wann trifft eine Collatz-Bahn einen kleineren Familienindex?

Wir zählen gewöhnliche Collatz-Schritte. Für gerade Zahlen gilt $T(x)=x/2$, für ungerade Zahlen $T(x)=3x+1$. Wir schreiben $F^t(x)=T^t(x)$. Untersucht wird die Familie

$$
A(k)=50815+2^{85}3^{63}k,\qquad k\ge0.
$$

Die frühere Arbeit hat für jedes Mitglied die minimale gemeinsame Frist 127 für das Treffen mit der Bahn irgendeines kleineren positiven Startwerts bestimmt. Hier geht es um die strengere Frage, wann ein Mitglied die Bahn eines kleineren **Familienindex** trifft. Die verschiedenen Startwerte dürfen bis zum Treffpunkt unterschiedlich viele Schritte machen. Ihre gemeinsame Frist ist das Maximum der beiden Schrittzahlen.

## Jede Bahn trifft die Familie

Für sämtliche Indizes gilt

$$
F^{138}(A(k))=V(k)=25463+3^{116}k.
$$

Sei $y>0$ mit $3\nmid y$. Die Potenzen von 2 durchlaufen alle invertierbaren Reste modulo $3^{116}$. Der Beweis bestimmt die 115 weiteren ternären Stellen nacheinander. Aus den drei Kandidaten für den nächsten Exponenten trifft genau einer die verlangte Stelle. Beginnend mit $2^{15}y$ erhalten wir einen Exponenten $15\le e<2\cdot3^{115}+15$ mit $2^e y\equiv25463\pmod{3^{116}}$. Da $2^e y\ge25463$, gibt es ein $k\ge0$ mit $2^e y=V(k)$. Durch Halbieren folgt $F^{138+e}(A(k))=y$.

Für einen beliebigen Startwert $n=2^d u>0$ mit ungeradem $u$ ist damit die früheste Zeit auf der Bahn von $n$, zu der irgendeine Familienbahn sie trifft, genau

$$
t(n)=\begin{cases}
0,&3\nmid n,\\
d+1,&3\mid n.
\end{cases}
$$

Im zweiten Fall sind $n,n/2,\ldots,u$ Vielfache von 3. Keine Familienbahn enthält solche Werte. Der nächste Wert $3u+1$ kann mit der Konstruktion getroffen werden. In beiden Fällen benötigt die Familienbahn weniger als $2\cdot3^{115}+153$ Schritte. Der qualitative Satz über die Hinlänglichkeit aller nichtkonstanten arithmetischen Folgen stammt von Kenneth M. Monks, *The Sufficiency of Arithmetic Progressions for the 3x+1 Conjecture*, Theorem 1.1.

Für die Größenfrage gilt beim konstruierten Zeugen $y\le V(k)<A(k)$. Insbesondere erhält man für $3\nmid n$ einen Startwert $A(k)>n$. Das liefert keinen Induktionsschritt auf $n$.

## Die genaue Induktionsbedingung

Die Collatz-Vermutung ist äquivalent zu

$$
\forall k>0\quad\exists \ell<k,\ t,s\ge0:\quad F^t(A(k))=F^s(A(\ell)).
$$

Für die Rückrichtung beginnt die starke Induktion mit $F^{277}(A(0))=1$. Eine Begegnung mit einer bereits behandelten Bahn führt wieder zur 1, auch wenn sie erst nach deren erstem Besuch bei 1 stattfindet. Das folgt aus dem Zyklus $1,4,2,1$. Weil jede positive Startbahn eine Familienbahn trifft, gilt dann Collatz für alle. Für die Hinrichtung kann man immer $\ell=0$ wählen, wenn man bereits weiß, dass jede Bahn 1 erreicht.

## Drei nachgewiesene Übergänge

In jeder Zeile läuft $z$ über alle nichtnegativen ganzen Zahlen. Die angegebenen Zeiten erfüllen $F^t(A(k))=F^s(A(\ell))$.

| Größerer Index $k$ | Kleinerer Index $\ell$ | $t$ | $s$ | Größenverhältnis |
|---|---|---:|---:|---|
| $480940+1048576z$ | $360705+786432z$ | 161 | 158 | $4\ell=3k$ |
| $1134093+1572864z$ | $756062+1048576z$ | 159 | 161 | $3\ell=2k$ |
| $1+2^{831}z$ | $2^{85}3^{364}z$ | 1379 | 269 | $10^{50}\ell<k$ |

Für $k=1$ ist $\ell=0$ die einzige Möglichkeit. Die Bahn von $A(1)$ steht nach 1378 Schritten bei 80, die Bahn von $A(0)$ enthält 80 zu keiner Zeit. Jede frühere Begegnung würde nach gleich vielen weiteren Schritten auf beiden Bahnen eine 80 auf der zweiten Bahn erzwingen. Im nächsten Schritt treffen sich die Bahnen bei 40. Daher ist 1379 für diesen Index die exakte Frist auf seiner eigenen Bahn, selbst bei unbegrenzter Zeit für die andere Bahn.

Für alle verschiedenen Indizes zusammen ist die frühestmögliche gemeinsame Frist 161. Der Beweis für die Untergrenze beschreibt die ersten 138 Schritte affin und die verbleibenden höchstens 22 Schritte über die Zahl der Halbierungen und die Positionen der ungeraden Schritte. Für jeden möglichen Gleichstand zeigt ein endliches Zertifikat die Gleichheit der Indizes. Die ersten beiden Tabellenzeilen belegen, dass die Grenze scharf ist. Das unabhängige Python-Programm bestimmt zudem alle Gleichstände mit verschiedenen Indizes bis zur gemeinsamen Frist 161 und findet genau die ersten beiden Tabellenzeilen. Es zerlegt ganze Indexklassen nach Parität und löst die entstehenden linearen Gleichungen in nichtnegativen ganzen Zahlen.

## Was Verfeinerung leisten kann

Zu jeder vorgegebenen gemeinsamen Frist $B\ge0$ setze

$$
Q=1+2^B\bigl(3^B\cdot50815+2^{B+1}3^B\bigr).
$$

Für jedes $k>0$ mit $\gcd(k,6)=1$ hat die Bahn von $A(Qk)$ innerhalb dieser Frist keine Begegnung mit einer Bahn $A(Q\ell)$ für $\ell<k$. Denn für beide Bahnen liegen die konstanten Terme nach Kreuzmultiplikation unter $Q$. Bei Gleichheit sind sie modulo $Q$ und damit exakt gleich. Nach Kürzen bleibt $2^f3^p k=2^e3^q\ell$. Wegen der Teilerfremdheit folgt $k\mid\ell$, und aus der positiven linken Seite folgt $\ell>0$. Also ist $k\le\ell$. Die Aussage betrifft ausschließlich die mit $Q$ ausgewählte Teilfamilie.

**Offen bleibt**, für jeden positiven Index außerhalb der drei bewiesenen Klassen einen kleineren Treffpartner zu erzwingen. Es fehlt eine aus dem Index berechenbare Frist, deren Gültigkeit für jeden dieser Indizes bewiesen ist.

## Nachprüfen

Im entpackten Verzeichnis führt `sh check.sh` mit Lean 4.33.1 und Python 3 alle Prüfungen aus. Der Build benötigt die Lean-Standardbibliothek. Ein abweichender Pfad zur Lean-Datei kann über `LEAN_BIN` angegeben werden. `python3 verify_returns.py` führt nur die unabhängige Ganzzahlprüfung aus.

- `UniversalMeeting.lean` beweist die Trefffrist für alle positiven Startwerte und die Äquivalenz zum Abstieg im Index.
- `IndexReturns.lean` beweist alle drei unendlichen Klassen, die Minimalität für den Index 1 und die Reduktion auf die übrigen Indizes.
- `WordOffsets.lean`, `Separation.lean`, `ClockTree.lean` und `InternalClock.lean` prüfen die Untergrenze 161.
- `RefinedFamilies.lean` beweist die Aussage über Teilfamilien zu beliebiger fester Frist.

[Projektaufgabe](https://lefttosolve.com/p/CollatzConjecture.collatz_conjecture) · [Frühere 127-Schritt-Familie](https://github.com/ipt01titus/open-math-agents/blob/99454a3a5f55a308a8ec082d5e9b110f231beaea/research/collatz/Collatz127.lean) · [Monks, Theorem 1.1](https://monks.scranton.edu/content/pubs/SufficiencyRev4.pdf)
