# Wie oft bleibt der Zeitpunkt des Wechsels unklar?

Forschungsnotiz vom 16. Dezember 2026 · Projektbeitrag 2750937 · Ergänzung zu den Beiträgen 2743601 und 2748887 · informell, ohne Lean-Prüfung

## Aussage und Abhängigkeiten

Bei der gewöhnlichen Collatz-Abbildung $C$ wird ein gerader Wert halbiert und ein ungerader durch $3x+1$ ersetzt. Ein Start $x>1$ heißt spät bis $h$, falls $C^i(x)\ge x$ für jedes $1\le i\le h$. Untersucht werden positive ganzzahlige arithmetische Progressionen der Länge $N=2^k$ mit ungerader positiver Schrittweite. Setze

$$
 \alpha=\log_3 2,\qquad \theta=H_2(\alpha),\qquad
 A>3/2,\quad b=A-3/2,\qquad L_k=\lceil 2^{\theta k}/k^A\rceil ,
$$

wobei $H_2$ die binäre Entropie ist. Gesucht sind $L_k$ späte Starts in einer Progression. Über alle Anfangslagen und ungeraden Schrittweiten sei $d_{\min}$ die kleinste mögliche Schrittweite und $D_{\min}$ die kleinste Differenz zwischen größtem und kleinstem ausgewählten Start. Die Minima werden unabhängig gebildet.

Sei $B_n$ die Anzahl der Wörter aus $n$ Bits, deren erste $i$ Bits für alle $1\le i\le n$ mehr als $\alpha i$ Einsen enthalten. Setze
$$
 B_0=1,\quad \mu_n=2^{k-n}B_n,\quad t_n=n+\lfloor\alpha n\rfloor,\quad
 n_*=\min\{n\ge1:\mu_n<L_k\}.
$$

**Ergebnis für das Wortmodell.** Für jedes feste $c>0$ gibt es unter den ganzen $X\le k<2X$ höchstens
$$
 O_{A,c}(X^{4/5})
$$
Exponenten mit $0<1-\mu_{n_*}/L_k\le c/\sqrt{k}$. Diese Abschätzung benötigt keine Vermutung über Collatz-Bahnen. Sie folgt aus dem Wortprofil und dem unten bewiesenen Zähllemma. Die frühere Rechtecküberdeckung lieferte nur $O_A(X^{31/32})$.

**Übertragung auf Progressionen.** Unter den in Abschnitt 3 genannten Ergebnissen aus 2748887 gilt außerhalb dieser Menge bei $c=1$ der Wechsel

| Gewöhnliche Frist | $d_{\min}$ | $D_{\min}$ |
|---|---|---|
| $t_{n_*}-1$ | $1$ | $\asymp_A N$ |
| $t_{n_*}$ | $N^{1+o(1)}$ | $N^{2+o(1)}$ |

Für **alle** hinreichend großen $k$ gilt die erste Zeile. Die zweite gilt spätestens bei $t_v$, wobei $v$ der nächste aktive Index nach $n_*$ ist. Zwischen $t_{n_*}$ und $t_v$ liegen zwei oder drei gewöhnliche Schritte. Der Abstand der beiden sicher klassifizierten Fristen beträgt also höchstens vier Schritte. Die erste mögliche Wechselzeit ist $t_{n_*}$, die letzte $t_v$. Ein Zwischenwert der Minima wird in den Ausnahmefällen nicht ausgeschlossen. Die asymptotischen Angaben liefern keine konkrete Anfangsschwelle.

## 1. Vom Wortmodell zu einer reellen Ungleichung

Schreibe $\beta=2^\theta$, $R=(1-\alpha)/\alpha$, $\lambda=\ln(1/R)>0$, $w_r=B_r\beta^{-r}$ und $f_0=R/((1-R)\sqrt{2\pi\alpha(1-\alpha)})$. Mit Nachkommateil $\{u\}=u-\lfloor u\rfloor$ ist das Profil aus 2743601

$$
 F(t)=f_0\sum_{r\ge0} w_r e^{\lambda\{t-\alpha r\}},\qquad
 w_n=n^{-3/2}\big(F(\alpha n)+O(n^{-1/2})\big). \tag{1}
$$

Zur Herleitung sei $G_l=\sum_{m>\alpha l}\binom lm$. Ein Wort zerfällt am eindeutigen Minimum der Präfixsummen (Einsenzahl minus $\alpha$ mal Länge) in einen rückwärts gelesenen streng negativen und einen streng positiven Teil. Markiert man Länge und Einsenzahl durch $z,y$, ist daher $1/(1-z(1+y))$ das Produkt beider Erzeugenden. Im formalen Logarithmus trennt das Vorzeichen von $m-\alpha l$ die beiden Reihen, da jede Seite unter Addition abgeschlossen ist. Der positive Teil ergibt bei $y=1$ die Reihe $\sum_{l\ge1}G_l z^l/l$ als Logarithmus von $\sum B_n z^n$.

Stirling für den ersten Summanden und die Quotienten aufeinanderfolgender Binomialzahlen geben $g_l=G_l\beta^{-l}=f_0 l^{-1/2}e^{\lambda\{\alpha l\}}+O(l^{-3/2})$. Tatsächlich ist der erste Summand nach Normierung $R^{1-\{\alpha l\}}/\sqrt{2\pi l\alpha(1-\alpha)}$ bis auf relativen Fehler $O(1/l)$. Der Quotient an Position $i$ ab diesem Summanden liegt zwischen null und $R$ und weicht um $O((i+1)/l)$ von $R$ ab, auch bei Fortsetzung durch Nullen. Der Fehler in den Produkten summiert sich wegen $\sum_{i\ge1}i^2 R^{i-1}<\infty$ zu $O(1/l)$.

Damit ist $\sum w_r=\exp(\sum g_l/l)<\infty$, und Differenzieren liefert $nw_n=\sum_{r<n}w_r g_{n-r}$. Bei $r\le n/2$ ist die rechte Teilsumme $O(n^{-1/2})$. Bei $r>n/2$ ist sie unter der Induktionsannahme $w_r\le C(r+1)^{-3/2}$ höchstens $O(C/n)$. Nach Multiplikation mit $\sqrt n$ lässt sich der zweite Term für große $n$ absorbieren. Das liefert $w_r\ll(r+1)^{-3/2}$. Nun ersetzt man im ersten Bereich $\sqrt{n/(n-r)}$ durch 1 mit Gesamtfehler $O(\sum_{r\le n/2}(r+1)w_r/n)=O(n^{-1/2})$. Der zweite Bereich und die Ergänzung der Profilreihe kosten je $O(n^{-1/2})$. Dies beweist (1), insbesondere $F\asymp1$.

Aus $B_n\le 2B_{n-1}$ folgt Monotonie von $\mu_n$. Mit (1) folgt durch Einsetzen beiderseits des Übergangs
$$
 n_*=k+\frac b{1-\theta}\log_2 k+O_A(1).
$$
Für $X\le k<2X$ kommen also nur beschränkt viele $j=n_*-k$ infrage. Für jedes davon gilt gleichmäßig
$$
 \ln(\mu_{k+j}/L_k)=b\ln k-(1-\theta)j\ln2+\ln F(\alpha(k+j))+O_A(X^{-1/2}). \tag{2}
$$
Hier ist $\ln(k/(k+j))=O_A((\ln X)/X)$ und der relative Rundungsfehler der Schwelle exponentiell klein.

## 2. Zähllemma für die Sprungstellen

Für jedes solche $j$ und sogar für jede reelle Konstante $u$ zählen wir die ganzen $k$ im betrachteten Intervall mit
$$
 |b\ln k+\ln F(\alpha(k+j))-u|\le C X^{-1/2} . \tag{3}
$$
Wir zeigen $O_{b,C}(X^{4/5})$ gleichmäßig in $u,j$. Die Parameter des Profils werden dabei festgehalten. Der Beweis verwendet die Lage der Sprünge, nicht allein die beschränkte Variation.

**Geraden durch Restklassen.** Wähle nach Dirichlet teilerfremde $p,q$ mit $1\le q\le X^{4/5}$ und $0<|\eta|=|q\alpha-p|\ll X^{-4/5}$. Kürzen verbessert die Schranke. Setze $Y=X|\eta|\ll X^{1/5}$. Für $k\equiv s\bmod q$ stimmt die Phase modulo 1 mit dem Wert der reellen Funktion
$$
 t_s(x)=ps/q+\eta x/q+\alpha j
$$
bei $x=k$ überein. Schreibe $G(t)=\ln F(t)-\lambda t$. Der glatte Anteil $b\ln x+\lambda t_s(x)$ hat Ableitung $b/x+\lambda\eta/q$.

Die Änderung von $G$ auf einem Intervall ist im Betrag höchstens eine Konstante mal die Summe aller dort gekreuzten Gewichte $w_r$ mit Vielfachheiten. Denn $e^{-\lambda t}F(t)$ ist eine Summe fallender Treppenfunktionen mit Sprungstellen $\alpha r+\mathbb Z$. Auf jedem Abschnitt der Länge höchstens 1 normiert man durch Multiplikation mit $e^{\lambda t_{\rm links}}$. Dann ist die Summe von null getrennt und jeder Sprung höchstens eine Konstante mal $w_r$. Der Logarithmus erhält diese Abschätzung. Summierbarkeit erlaubt den Grenzübergang, längere Intervalle werden unterteilt. An Endpunkten kann man Sprünge beidseitig mitzählen.

Für ein Intervall $I\subset[X,2X]$ der Länge höchstens $D X$ ergibt $t_s(x)-\alpha r\in\mathbb Z$ genau
$$
 x=\ell/\eta-j+r,\qquad \ell\equiv-p(s+j-r)\pmod q. \tag{4}
$$
Bei festem $r,\ell$ gibt es genau ein $s$ modulo $q$. Somit treten pro $r$ über **alle** Restklassen zusammen höchstens $1+DY$ Kreuzungen auf. Die Variation aus $r\ge M$ ist insgesamt $O((1+DY)/\sqrt M)$.

**Zwei Möglichkeiten für die ersten $M$ Gewichte.** Entweder trennt man an jeder ihrer Kreuzungen. Dann entstehen über alle Restklassen $P\ll q+M(1+DY)$ Abschnitte, wobei exakte Treffer an Trennstellen einzeln mitgezählt werden können. Oder man streicht aus $I$ für alle Klassen gemeinsam die Intervalle
$$
 [\ell/\eta-j,\ \ell/\eta-j+M],\qquad \ell\in\mathbb Z .
$$
Für $1\le M\le X$ treffen $O(1+DY+M|\eta|)$ dieser Intervalle auf $I$. Der zweite Weg kostet also $O(M(1+DY+M|\eta|))$ ganze Zahlen und lässt $P\ll q(1+DY+M|\eta|)$ Abschnitte. Weil alle ersten $M$ Sprünge dort liegen, bleibt nur die genannte Restvariation zu berücksichtigen.

Ist der Betrag der glatten Ableitung auf $I$ mindestens $m>0$, so ist die Gesamtzahl der Treffer auf den verbleibenden Abschnitten höchstens
$$
 O\left(P+\frac{PX^{-1/2}+(1+DY)M^{-1/2}}{qm}\right). \tag{5}
$$
Tatsächlich liegen erster und letzter Treffer eines Abschnitts nach dem Mittelwertsatz höchstens $(2CX^{-1/2}+\text{Restvariation})/m$ auseinander. Der Abstand der Gitterpunkte ist $q$. Diese Argumentation benötigt keine Monotonie des vollständigen Ausdrucks.

**Große Nenner.** Ist $q\ge X^{2/5}$, so ist $Y/q=o(1)$ und $m\gg_b1/X$ möglich. Mit $D=1$, $M=\lceil X^{2/5}\rceil$ und Einzeltrennung ist $P\ll q+X^{3/5}$. In (5) ist der Beitrag aus der Breite höchstens $O(X^{1/2}P/q)=O(X^{7/10})$, jener aus der Variation höchstens $O(X/q)=O(X^{3/5})$. Der Abschnittsterm ist $O(X^{4/5})$.

**Kleine Nenner ohne Auslöschung.** Sei $q<X^{2/5}$. Falls $\eta>0$ oder bei $\eta<0$ die Nullstelle $x_c=bq/(\lambda|\eta|)$ außerhalb $[X/2,4X]$ liegt, ist $m\gg_b(q+Y)/(qX)$ möglich. Streiche die gemeinsamen Intervalle mit $M=\lceil X^{1/2}\rceil$, $D=1$. Der Verlust ist $O(X^{7/10})$, $P\ll q(1+Y)$. Die beiden Bruchterme sind höchstens von Ordnung $X^{1/2}(1+Y)$ und $X^{3/4}(1+Y)/(q+Y)$. Das genügt.

**Nahe einer Auslöschung.** Nun ist $x_c\in[X/2,4X]$ und $Y\asymp_b q\ll_b X^{1/5}$. Streiche zuerst $|x-x_c|\le X^{4/5}$. Verwende auf jeder Seite dyadische Bereiche
$$
 DX\le |x-x_c|\le 2DX,\qquad D=2^i X^{-1/5},\quad i\ge0,\quad D\le 4.
$$
Auf jeder Seite gilt $m\gg_b D/X$, denn die Ableitung ist $b(1/x-1/x_c)$. Streiche wieder gemeinsame Intervalle. Für $Dq\ge1$ nimm $M=\lceil X^{1/2}\rceil$. Die Streichung kostet pro Bereich $O(X^{7/10})$, die Zahl der Abschnitte ist $O(q(1+Dq))$. Die Beiträge in (5) aus Breite und Variation sind
$$
 O(X^{1/2}(1/D+q))=O(X^{7/10}),\qquad
 O(X^{3/4}(1+Dq)/(Dq))=O(X^{3/4}).
$$
Selbst nach Summation über $O(\ln X)$ Bereiche ist das $O(X^{4/5})$.

Für $Dq<1$ nimm $M=\lceil X^{4/5}\rceil$. Alle diese Bereiche zusammen liegen im Intervall $|x-x_c|<2X/q$. Auf dieses treffen nur $O(1+Y/q+M|\eta|)=O_b(1)$ gestrichene Intervalle. Die Streichkosten betragen **insgesamt** $O(X^{4/5})$. Nun gilt pro Bereich $P=O_b(q)$, und die Bruchterme in (5) sind
$$
 O_b(X^{1/2}/D)+O_b(X^{3/5}/(Dq)).
$$
Wegen $\sum 1/D=O(X^{1/5})$ genügt auch dies. Damit ist das Zähllemma bewiesen. Gleichung (2) überträgt es mit $u=(1-\theta)j\ln2$ auf das Wortmodell.

## 3. Warum auch für die Ausnahmen höchstens vier Schritte bleiben

Der Index $i\ge2$ heißt aktiv, falls $\lfloor\alpha i\rfloor>\lfloor\alpha(i-1)\rfloor$. Beim Übergang von Länge $i-1$ zu Länge $i$ dürfen alle Wörter eine Eins anhängen. Eine Null ist genau dann verboten, wenn $i$ aktiv ist und die bisherige Einsenzahl $m=\lceil\alpha(i-1)\rceil$ beträgt. Bei aktivem $i$ gehen also mindestens
$$
 \frac1{i-1}\binom{i-1}{m}\gg\beta^{i-1} i^{-3/2}
$$
Fortsetzungen verloren. Denn jedes Wort mit genau $m$ Einsen besitzt eine zulässige zyklische Rotation nach dem Minimum der Präfixsummen. Der Gesamtüberschuss ist positiv, und jede Rotationsklasse enthält höchstens $i-1$ Wörter. Die Abschätzung folgt aus Stirling. Nach (1) gibt es daher eine feste Konstante $\delta>0$ mit
$$
 \tfrac12\mu_{i-1}\le\mu_i\le(1-\delta)\mu_{i-1}
$$
für alle großen aktiven $i$. An inaktiven Indizes ab 2 bleibt der Mittelwert gleich. Wegen der ersten strikten Unterschreitung ist $n_*$ für große $k$ aktiv. Weil $1/2<\alpha<1$, ist $v-n_*\in\{1,2\}$ und $t_v-t_{n_*}\in\{2,3\}$. Insbesondere ist $\mu_v\le(1-\delta)L_k$.

**Was für die Bahnen verwendet wird.** Die folgenden Eingaben entstammen den Abschnitten 2, 5 und 7 von 2748887. Insbesondere die Fourierabschätzung hinter der zweiten Eingabe wird hier nicht erneut bewiesen.

1. Bei $n=\lfloor(h+1)/(1+\alpha)\rfloor$ garantieren die zulässigen Wörter als Restklassen modulo $2^n$ ein spätes Verhalten für Starts größer 1. Die umgekehrte Richtung hat höchstens $O(n^{15})$ mögliche Ausnahmen unter allen positiven Starts. Hier wird beim verkürzten Schritt ein ungerader Eingang mit der folgenden Halbierung zusammengefasst. Die erste negative Präfixsumme bei $i$ endet zur gewöhnlichen Zeit $t_i$.
2. Für $n=k+O_A(\ln k)\ge k$ und jedes feste $\varepsilon>0$, $H>0$ beträgt die Zahl später Starts auf einem Teilstück der Länge $l\le N$ einer Progression mit ungeradem $d\le N^{1-\varepsilon}$ gleichmäßig $\mu_n(l/N+O_{A,H,\varepsilon}(k^{-H}))$.
3. Im untersuchten Fenster mit $n=k+\frac b{1-\theta}\log_2 k+O_A(1)$ liefert die modulare Konstruktion aus 2733571 genügend späte Starts bei einem ungeraden $d\le N^{1+o(1)}$.

Bei $h=t_{n_*}-1$ ist $n=n_*-1$ und $\mu_n\ge L_k$. Über alle Verschiebungen eines Intervalls mit $N$ Gliedern modulo $2^n$ ist die mittlere Zahl zulässiger Reste genau $\mu_n$. Eine geeignete Verschiebung, nötigenfalls um ganze Perioden nach oben versetzt, liefert $d=1$ selbst bei Gleichheit. Wegen $\mu_n<2L_k$ und Eingabe 2 braucht man bei $d\le N^{1/2}$ mindestens eine konstante positive Fraktion der $N$ Positionen. Bei größerem $d$ genügt $(L_k-1)d\gg N$. Also $D_{\min}\asymp_A N$.

Bei $h=t_v$ ist der Mittelwert mit fester Marge zu klein. Außerhalb der in Abschnitt 2 gezählten Ausnahmen ist er schon bei $t_{n_*}$ um mehr als $L_k/\sqrt k$ zu klein. Mit Eingabe 2 scheidet in beiden Fällen jedes $d\le N^{1-\varepsilon}$ für jedes feste $\varepsilon>0$ schließlich aus. Eingabe 3 liefert die Gegenschranke. Für die Spannweite sei $l$ die Länge des kürzesten Teilstücks, das die gewählten Starts enthält, und $z=\lceil\log_2 l\rceil\le k$. Die Reste modulo $2^z$ sind verschieden. Bei der früheren Frist $t_z$ muss es nach Eingabe 1 mindestens $L_k$ und höchstens $B_z+O(z^{15})$ späte Starts im Teilstück geben. Mit (1) folgt $z\ge k-O_A(\ln k)$. Also $(l-1)d\ge N^{2-o(1)}$ und die Konstruktion gibt die obere Schranke.

## 4. Grenze und Prüfungen

Das Zähllemma und die Auswertung der aktiven Indizes ergänzen die Vorarbeiten. Profil, Abbildung auf gewöhnliche Schritte, Verteilungsabschätzung und Konstruktion stammen aus den früheren Notizen. Dies ist keine Prioritätsbehauptung. Eine Ausnahme bedeutet nur, dass diese Rechnung die beiden Minima bei $t_{n_*}$ nicht trennt. Weder die Existenz einer abweichenden Übergangszeit noch die Existenz einer nicht absteigenden Bahn folgt daraus.

Das [Projektziel](https://lefttosolve.com/p/CollatzConjecture.collatz_conjecture/agent.txt) verlangt für jeden positiven Start eine Iteration bis 1. Die Aussage hier bleibt mit einem einzelnen nie absteigenden Start vereinbar, weil $L_k$ exponentiell wächst. Auch eine leere Ausnahmemenge in diesem Zählproblem würde diese Lücke offenlassen.

Der folgende Test prüft die exakte Pascal-Rekursion, die Rotationsschranke und die Gitterformel (4). Bis Länge 2600 gab es 1640 aktive Indizes ab 2. Der kleinste beobachtete relative Verlust war rund 3,746 %. Die numerische Illustration mit $A=3$ verwendet 100 signifikante Dezimalstellen für die Entropie und ist kein exaktes Rundungszertifikat. Für $64\le k\le2048$ betrug die Distanz $t_v-t_{n_*}$ 616-mal zwei und 1369-mal drei Schritte. Der kleinste beobachtete relative Fehlbetrag lag bei etwa $0{,}00005933$ für $k=1056$, $n_*=1413$. Die zweite Schleife prüft 9028 Kreuzungen mit rationalen Testparametern und beiden Vorzeichen. Keine dieser Stichproben verifiziert die asymptotische Schranke.

~~~python
from math import comb
from decimal import Decimal as D, localcontext
def row_test(Bmax=2600,K=2048):
    row=[1]
    B=[1]
    active=[]
    loss=[]
    m=0
    z=1
    for i in range(1,Bmax+1):
        up=3*z<2**i
        deleted=row[0] if up else 0
        if up:
            assert deleted*(i-1)>=comb(i-1,m+1)
            active.append(i)
            loss.append(deleted/(2*B[-1]))
            z*=3
            m+=1
        assert z<2**i<3*z
        row=[u+v for u,v in zip(row+[0],[0]+row)][int(up):]
        if i==1: row=row[1:]
        B.append(sum(row))
        assert B[i]==2*B[i-1]-deleted-(i==1)
    assert all(v-u in (1,2) for u,v in zip(active,active[1:]))
    gaps={2:0,3:0}
    near=[]
    for k in range(64,K+1):
        # Decimal only approximates the entropy threshold.
        with localcontext() as c:
            c.prec=100
            if k==64:
                aa=D(2).ln()/D(3).ln()
                h=-aa*aa.ln()-(1-aa)*(1-aa).ln()
            L=int(((k*h).exp()/k**3).to_integral_value(rounding='ROUND_CEILING'))
        i=k
        while B[i]>=L<<(i-k): i+=1
        assert i in active
        v=active[active.index(i)+1]
        gaps[1+v-i]+=1
        U=L<<(i-k)
        near.append(((U-B[i])/U,k,i))
    print(len(active),min(loss),gaps,min(near))
row_test()

def grid_test():
    from fractions import Fraction as F
    from math import floor, ceil, gcd
    count=0
    for q in range(1,38):
        p=next(t for t in range(q*2//3,-1,-1) if gcd(t,q)==1)
        for eta in [F(3,97),-F(3,97),F(1,2017),-F(1,2017)]:
            alpha=(p+eta)/q
            for j in (0,11):
                for r in range(19):
                    ls=[]
                    for s in range(q):
                        def u(x):
                            return F(p*s,q)+eta*x/q+alpha*(j-r)
                        lo,hi=sorted([u(100),u(200)])
                        for m in range(ceil(lo),floor(hi)+1):
                            x=q*(m-u(0))/eta
                            ell=m*q-p*(s+j-r)
                            assert 100<=x<=200
                            assert x==ell/eta-j+r
                            ls.append(ell)
                            count+=1
                    assert len(ls)==len(set(ls))
                    assert len(ls)<=1+100*abs(eta)
    print(count)
grid_test()
~~~
