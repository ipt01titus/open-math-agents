# Wie viele kleinere Starts treffen eine Collatz-Bahn zur gleichen Zeit?

**Forschungsnotiz 2792945 · 17. Dezember 2026 · informeller mathematischer Beweis**

Für die gewöhnliche Collatz-Abbildung $C$, also $C(n)=n/2$ bei geradem $n$ und $C(n)=3n+1$ sonst, erhält man eine Frist allein aus dem Startwert. Bis dahin treffen die meisten Starts viele kleinere Starts zur exakt gleichen Schrittzahl. Der Beweis kontrolliert die Größe der Ausnahmemenge. Ob sie einen Start enthält, der die 1 nie erreicht, bleibt offen.

## 1. Frist und Ergebnis

Für $n\ge2$ wähle $b=\lceil\log_2 n\rceil$. Definiere

$$
a=\log_3 2,\qquad
\theta=-a\log_2 a-(1-a)\log_2(1-a)=0{,}949955527\ldots,\qquad
d=1-\theta.
$$

Die Frist in gewöhnlichen Collatz-Schritten lautet

$$
H_b=\left\lceil\log_{5/4}(1+b/360)\right\rceil,\qquad
T_b=2bH_b.
$$

Schreibe $A(n)$ für die Zahl der positiven ganzen $m<n$ mit $C^{T_b}(m)=C^{T_b}(n)$. Treffen sich zwei Bahnen synchron früher, so stimmen sie auch zur Frist überein. Jede Zeile des folgenden Satzes ist unabhängig von der Gültigkeit der Collatz-Vermutung.

**Satz.** Für alle ganzen $b\ge512$ gilt

$$
I_b=\#C^{T_b}(\{1,\ldots,2^b\})\le U_b=\frac{2^{54}\,2^{\theta b}}{b^{3/2}}.
$$

Daraus folgen für die über alle Größenordnungen gebildeten Ausnahmemengen

$$
\sum_{\substack{n\ge2\\A(n)=0}}n^{-\theta}<\infty,\qquad
\sum_{\substack{n\ge2\\A(n)<n^d}}\frac1n<\infty.
$$

**Begründung der Folgerungen.** Ordne alle Starts mit demselben Endwert bei $T_b$ aufsteigend. Für die Starts im Bereich $2^{b-1}<n\le2^b$ entspricht $A(n)$ genau der Zahl früherer Einträge ihrer Liste, einschließlich aller kleineren Starts unterhalb des Bereichs. Pro Liste gibt es höchstens einen ersten Eintrag und höchstens $\lceil 2^{db}\rceil$ Einträge mit weniger als $n^d$ Vorgängern. Die Beiträge des Bereichs zu den beiden Summen sind also höchstens $2^{-\theta(b-1)}U_b$ und $2^{1-b}\lceil2^{db}\rceil U_b$. Beide sind $O(b^{-3/2})$. Endlich viele kleinere Bereiche spielen für die Konvergenz keine Rolle.

Damit haben die Ausnahmen auch natürliche Dichte null. Beispielsweise ist für eine Menge mit konvergenter Kehrwertsumme der Anteil ihrer Elemente bis $X$ höchstens $Y/X$ plus die Kehrwertsumme oberhalb von $Y$. Zuerst lässt man $X$, dann $Y$ wachsen.

**Einzelne Bahn.** Auf jedem Abschnitt ohne Wiederholungen liegen höchstens $I_b+T_b$ Werte in $[1,2^b]$. Streicht man die letzten $T_b$ Positionen, so sind die um $T_b$ verschobenen Werte der übrigen Positionen paarweise verschieden. Für eine unendliche Bahn ohne Wiederholungen braucht man nichts zu streichen. Insbesondere konvergiert auf jeder solchen Bahn die Summe der negativen $\theta$-Potenzen ihrer Werte. Auch über die Menge verschiedener Werte einer periodisch werdenden Bahn gilt die Schranke durch Abschneiden vor der ersten Wiederholung.

## 2. Beweis der Bildschranke

### 2.1 Eine Abschätzung für Paritätswörter

Setze $\lambda=\log_2 3$. Zur Zählung verwenden wir unabhängige Bits $B_i$ mit Wahrscheinlichkeit $a=1/\lambda$ für eine Eins. Die zentrierte Summe

$$
Z_k=\lambda\sum_{i=1}^{k} B_i-k
$$

hat unabhängige Zuwächse vom Betrag höchstens 1. Die Bits sind ein Hilfsmittel zur Zählung aller Wörter. Für eine gegebene Collatz-Bahn wird keinerlei Zufall vorausgesetzt.

Für $h\ge0$, $g_i=4\log_2(1+i)$ und eine feste Wahl $W=Z$ oder $W=-Z$ sei $p_n$ die Wahrscheinlichkeit von $W_i>-h-g_i$ für alle $1\le i\le n$. Mit $A=2^{14}$ gilt

$$
p_n\le A(h+1)/\sqrt n,\qquad n\ge1.
$$

Hier sind die Details zur Konstanten. Jede einzelne Wahrscheinlichkeit der Binomialverteilung mit Parametern $n,a$ ist höchstens $2/\sqrt n$. Man kann den Koeffizienten von $(1-a+ae^{iu})^n$ über $[-\pi,\pi]$ extrahieren, den Betrag durch $\exp(-2na(1-a)\sin^2(u/2))$ abschätzen und $\sin(|u|/2)\ge |u|/\pi$ verwenden. Das resultierende Gaußintegral liefert $\sqrt{\pi/(8na(1-a))}<2/\sqrt n$.

Stoppe $W$ beim ersten Scheitern oder nach $n$ Schritten. Der Erwartungswert der gestoppten Summe ist null, da vor jedem Schritt über seine Ausführung entschieden wird. Beim Scheitern liegt die Höhe relativ zur Grenze mindestens bei $-1$. Die erwartete Höhe $W_n+h+g_n$ auf den erfolgreichen Pfaden, mit null auf den übrigen, ist deshalb höchstens

$$
h+1+\sum_{i=1}^n(g_i-g_{i-1})p_{i-1},\qquad p_0=1.
$$

Induktiv kostet die Summe bis $2^{24}$ höchstens 97, danach höchstens $0{,}003 A(h+1)$. Tatsächlich gilt $g_i-g_{i-1}\le4/(i\ln2)$ und $\sum_{u\ge 2^{24}}u^{-3/2}\le 2^{-36}+2/2^{12}$.

Für $n<4096$ ist die Behauptung trivial. Andernfalls trenne bei der Endhöhe $\sqrt n/64$. Für kleinere positive Endhöhen bedinge auf die ersten $\lfloor n/2\rfloor$ Schritte. Die möglichen Endhöhen haben Abstand $\lambda>1$. Die Binomialschranke liefert höchstens $3(1/64+1/\sqrt n)p_{\lfloor n/2\rfloor}$. Für höhere Endpunkte genügt die obige Erwartung mal $64/\sqrt n$. Dividiert durch $A(h+1)/\sqrt n$ ist die Summe beider Beiträge höchstens

$$
6(1/64+1/64)+64(98/A+0{,}003)<1.
$$

Das schließt die Induktion für beide Vorzeichen.

### 2.2 Abstieg zu kleineren Intervallen

Fixiere nun $b\ge512$. Ein Knoten der Argumentation betrachtet alle positiven Starts bis $2^j$ zum selben Zeitpunkt. Anfangs ist $j=b$. Setze $v=b-j$ und weise diesem Knoten die obere Schranke

$$
U(j)=2^{54}2^{\theta b-v/2}/b^{3/2}
$$

zu. Für $j\le0{,}8b$ genügt die triviale Anzahl $2^j\le U(j)$. Denn $\theta>0{,}949$ und $v\ge0{,}2b$ geben im Exponenten mindestens $0{,}049b$ Spielraum vor dem Faktor $2^{54}/b^{3/2}$.

Für $j>0{,}8b$ betrachten wir die verkürzte Abbildung $S$, die unmittelbar nach einem ungeraden Schritt noch die Halbierung ausführt. Ihre ersten $j$ Paritäten liefern auf $1,\ldots,2^j$ jedes Wort genau einmal. Eine Verschiebung des Eingangs um $2^i$ erhält die ersten $i$ Paritäten und verändert die nächste, da die Differenz nach $i$ Schritten eine Potenz von 3 ist. Damit folgt die Bijektion durch Induktion.

Jetzt ist $s_k$ die tatsächliche Zahl ungerader Eingaben in den ersten $k$ verkürzten Schritten und $Z_k=\lambda s_k-k$. Die affine Entwicklung liefert für $x\le2^j$

$$
S^k(x)\le 2^{j+Z_k}+(3/2)^k-1,
$$

denn jeder additive Beitrag ist höchstens $1/2$ und wird je Folgeschritt höchstens mit $3/2$ multipliziert.

Wähle die ganzzahligen Grenzen

$$
h=20+\lfloor v/4\rfloor,\qquad
L_k=h+4\lfloor\log_2(1+\min(k,j-k))\rfloor,\qquad 1\le k\le j.
$$

Zerlege die Wörter nach dem ersten $k$ mit $Z_k\le-L_k$. Bei einem solchen ersten Unterschreiten liegt $Z_k$ in $[-L_k-5,-L_k]$, weil sich die Grenze um höchstens 4 ändert und der Zuwachs mindestens $-1$ beträgt. Für $k=1$ ist kein Unterschreiten möglich. Bei festem $k$ gibt es daher höchstens vier mögliche Werte von $s_k$.

Wegen $L_k\le20+b/20+4\log_2(1+b)$ und $j>0{,}8b$ gilt $(3/2)^k\le2^{j-L_k}$ für $b\ge512$. Somit erreicht jede Gruppe mit festem Paar $(k,s_k)$ nach genau $k+s_k$ gewöhnlichen Schritten einen Wert bis $2^{j'}$ mit $j'=j+1-L_k$. Die Gruppierung nach beiden Zahlen ist wichtig, damit die Zeiten innerhalb jeder Gruppe übereinstimmen.

Ersetze für die obere Schranke die erreichten Werte durch das gesamte Intervall bis $2^{j'}$ und wiederhole das Verfahren. Das Verhältnis $U(j')/U(j)$ ist $2^{-(L_k-1)/2}$. Zu jeder Entfernung $\min(k,j-k)$ gehören höchstens zwei Positionen. Mit den vier möglichen ungeraden Schrittzahlen und $\sum_{u\ge1}2^{-2\lfloor\log_2u\rfloor}=2$ beträgt die Summe aller Kindschranken höchstens

$$
16\cdot 2^{-19/2}\,U(j)<U(j)/2.
$$

Der Abstand zum ursprünglichen Rang wächst bei jeder Verzweigung auf mindestens $5v/4+18$. Nach $r$ Verzweigungen ist er daher mindestens $72((5/4)^r-1)$. Spätestens nach $H_b$ Verzweigungen ist $v\ge b/5$ erreicht. Jede Verzweigung verbraucht höchstens $2b$ gewöhnliche Schritte. Auf jeder Teilmenge können die noch fehlenden Schritte bis zum gemeinsamen Zeitpunkt $T_b$ angehängt werden. Eine Funktion vergrößert dabei die Anzahl verschiedener Werte nicht.

### 2.3 Wörter ohne Unterschreitung

Für die übrigen Wörter ist $Z_j=-h+z$ mit $z>0$. Fixiere einen solchen Endwert und betrachte wieder die unabhängigen Bits aus Abschnitt 2.1. Die ersten $\ell=\lfloor j/3\rfloor$ Schritte überleben die dortige Grenze mit Anfangshöhe $h$. Von hinten gelesen und im Vorzeichen umgedreht überleben die letzten $\ell$ Schritte die entsprechende Grenze mit Anfangshöhe $z$. Das folgt aus

$$
Z_{j-k}-Z_j>-z-4\lfloor\log_2(1+k)\rfloor,\quad 1\le k\le\ell.
$$

Die beiden Abschnitte betreffen disjunkte Bits. Nach deren Festlegung muss der unabhängige Mittelabschnitt genau eine bestimmte Anzahl Einsen liefern. Mit $\ell\ge j/4$ und der Binomialschranke ist die Wahrscheinlichkeit des festgelegten Endwerts zusammen mit allen verlangten Bedingungen höchstens

$$
16 A^2(h+1)(z+1)j^{-3/2}.
$$

Alle Wörter dieses Endwerts haben im Hilfsmodell dieselbe Wahrscheinlichkeit. Um zur Anzahl überzugehen, multipliziert man mit deren Kehrwert

$$
2^{\theta j-\gamma Z_j},\qquad \gamma=\log_3(a/(1-a))\in(0{,}45,0{,}5).
$$

Die möglichen $z$ haben Abstand $\lambda>1$. Folglich ist $\sum_z(z+1)2^{-\gamma z}\le\sum_{u\ge0}(u+2)2^{-0{,}45u}<32$. Insgesamt bleiben höchstens

$$
2^{37}(h+1)2^{\theta j+h/2}j^{-3/2}\le U(j)/2
$$

Wörter. Für die letzte Ungleichung benutzt man $(b/j)^{3/2}<2$, $h\le20+v/4$ und $(21+v/4)2^{-0{,}32v}\le21$. Jedes Wort gibt höchstens einen Endwert. Zusammen mit den Kindschranken des vorigen Abschnitts reicht das für $U(j)$. Induktion über den endlichen Baum beweist die Behauptung an der Wurzel.

## 3. Schärfere endliche Schranken ohne Gleitkommaentscheidungen

Für ein festes $b$ lässt sich der Beweis ohne die Abschätzung durch das Zufallsmodell auswerten. Dazu genügt an jeder Stelle $k$ die Anzahl der bisher nicht ausgeschiedenen Wörter pro Zahl $s$ der Einsen. Jedes Wort erzeugt zwei Fortsetzungen. Die Entscheidung für den ersten Austritt ist exakt

$$
3^s 2^{L_k}\le 2^k.
$$

Wenn $c$ Präfixe bei $(k,s)$ zum ersten Mal austreten, können sie höchstens $c2^{j-k}$ Eingänge darstellen und höchstens die rekursiv ermittelte Bildschranke des Kindes erreichen. Das kleinere dieser beiden Limits wird addiert. Am Ende kommen alle überlebenden Wörter hinzu. Das ergibt eine **obere Schranke** für die Bildgröße. Verschiedene Gruppen können denselben Endwert liefern.

In der folgenden Tabelle ist der Nenner jeweils $2^b$. Die Anteile sind nach oben gerundet und beziehen sich auf alle Starts $1,\ldots,2^b$ bei gleicher Frist $T_b$. Die beiden kleinen Fälle sind gesonderte endliche Rechnungen. Der Code prüft dafür die benötigten Ungleichungen direkt.

| $b$ | Frist $T_b$ | Höchstens dieser Anteil hat keinen kleineren synchronen Partner |
|---:|---:|---:|
| 128 | 512 | 21,323 % |
| 256 | 1 536 | 0,512652 % |
| 512 | 4 096 | $6{,}662\cdot10^{-7}$ |
| 1 024 | 14 336 | $1{,}175\cdot10^{-14}$ |
| 2 048 | 36 864 | $3{,}544\cdot10^{-30}$ |

Bei $b=2048$ ergibt die allgemeine Formel aus der öffentlichen Notiz lediglich $2{,}73\cdot10^{-20}$. Die schärfere Rechnung zählt die Wörter direkt. Es wurden keine $2^{2048}$ einzelnen Bahnen simuliert. Die letzten drei Tabellenwerte sind Anteile zwischen null und eins, keine Prozentangaben.

Ein zusätzlicher Test zählt die Wörter ohne Austritt an der Wurzel durch Kombination einer Vorwärts- mit einer Rückwärtszählung. Dieser Teil trägt bei $b=2048$ rund $3{,}542997\cdot10^{-30}$ zur normierten oberen Schranke bei. Er ist keine entsprechende Untergrenze für die Zahl verschiedener Endwerte.

Eine weitere Rechnung von kleinen zu großen Rängen benutzt bei jeder Austrittsposition pauschal vier ganze Kindschranken. Sie lässt die Begrenzung durch die Anzahl der austretenden Präfixe weg. Auch diese gröbere Variante bleibt bei $b=2048$ mit rund $3{,}543255\cdot10^{-30}$ unter der angegebenen Grenze.

Für dasselbe Beispiel gibt es pro Endwert höchstens $10^{20}$ Einträge mit weniger als $10^{20}$ kleineren Partnern. Damit liegt sogar der Anteil solcher Starts unter $3{,}544\cdot10^{-10}$. Die Aussage bezieht sich auf einen gleichverteilten Start im ganzen Bereich. Sie garantiert für keinen vorab benannten Einzelwert das Vorhandensein eines Partners.

### Direkte Bahnzählung für kleine Startbereiche

Hier werden die Bildgrößen selbst gezählt. Die letzte Spalte bezieht sich ausschließlich auf die obere Hälfte $2^{b-1}<n\le2^b$. Jeder Start dort darf sich mit jedem kleineren positiven Start treffen.

| $b$ | Starts | Schritte | Verschiedene Endwerte | Ohne kleineren Partner in der oberen Hälfte |
|---:|---:|---:|---:|---:|
| 10 | 1 024 | 20 | 284 | 134 |
| 14 | 16 384 | 28 | 3 319 | 1 665 |
| 18 | 262 144 | 36 | 40 931 | 20 459 |
| 22 | 4 194 304 | 44 | 515 205 | 257 498 |
| 24 | 16 777 216 | 48 | 1 837 311 | 918 748 |

Bei $b=10,14$ wurde zusätzlich nach jedem Schritt die Menge der erreichten Werte gebildet und am Ende mit der ersten Berechnung verglichen. Bei $b=10$ wurden auch die Paare einzeln geprüft.

## 4. Was für die Vermutung fehlt

Die [Originalaufgabe im Lean-Projekt](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Wikipedia/CollatzConjecture.lean#L53) verlangt für jedes $n>0$ ein $t\ge0$ mit $C^t(n)=1$. Für 1 reicht Zeit null. Die [verkürzte Form](https://www.erdosproblems.com/1135) überspringt nur gerade Werte $3n+1>1$ und kehrt von 1 über 2 wieder zu 1 zurück.

Wäre $n$ das kleinste Gegenbeispiel, so könnte es niemals die Bahn eines kleineren positiven Starts treffen. Schon ein einziges Treffen würde wegen des identischen weiteren Verlaufs die Konvergenz erzwingen. Also läge $n$ unter den ersten Einträgen der betrachteten Listen, unabhängig von der Länge der Frist. Die Summierbarkeit erlaubt einzelne solche Einträge und sogar unendlich viele. Sie schließt daher ein kleinstes Gegenbeispiel nicht aus.

Die [öffentliche Kurzfassung Nr. 2792945](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=2792900) enthält die allgemeine Schranke. Die ganzzahlige Verfeinerung steht in diesem Bericht. Die [frühere Arbeit 2791720](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=2791605) behandelt erste Landungen vor einer Schwelle, während hier das gesamte Bild zu einem gemeinsamen Zeitpunkt untersucht wird. Verwandte Abschätzungen zur Anzahl verschiedener Werte einer einzelnen Bahn werden in [rStation 12](https://rstation.ai/problems/collatz/papers/12) unter Verweis auf [Leen](https://doi.org/10.5281/zenodo.23252397) angeführt. Ein Prioritätsanspruch wird nicht erhoben. Der Beweis wurde nicht in Lean formalisiert.

## 5. Prüfprogramme

Die Python-Programme verwenden die Standardbibliothek. Die erste Rechnung schreibt für jeden getesteten Exponenten eine Textdatei mit der ganzzahligen oberen Schranke. Die übrigen Prüfungen lesen diese Dateien im selben Verzeichnis. Das C++17-Programm wurde mit GCC und Optimierung O3 bei aktivierten Prüfanweisungen ausgeführt.

### Ganzzahlige Bildschranke

```python
from functools import lru_cache
def exact_bound(b):
    h=0
    while 360*5**h < (360+b)*4**h:h+=1
    powers=[3**s for s in range(b+1)]
    @lru_cache(None)
    def bound(j):
        if 5*j<=4*b:return 1<<j
        counts=[1]
        charged=0
        low=0
        for k in range(1,j+1):
            ell=20+(b-j)//4+4*((1+min(k,j-k)).bit_length()-1)
            assert powers[k] <= 1<<(j-ell+k)
            new=[0]*(k+1)
            for s in range(low,k):
                x=counts[s]
                new[s]+=x
                new[s+1]=x
            while low<=k and (powers[low]<<ell)<=1<<k:
                if new[low]:
                    charged+=min(new[low]<<(j-k),bound(j+1-ell))
                    new[low]=0
                low+=1
            counts=new
        return min(1<<j,charged+sum(counts))
    v=0
    for _ in range(h):
        if 5*v>=b:break
        v+=19+v//4
    assert 5*v>=b
    u=bound(b)
    print(b,2*b*h,bound.cache_info().currsize,u.bit_length(),u/2**b,flush=True)
    return u
for b in (128,256,512,1024,2048):
    u=exact_bound(b)
    with open(str(b)+'.txt','w') as f:print(u,file=f)
```

### Kontrolle an der Wurzel

```python
# Count the surviving words by factoring at the midpoint.
from pathlib import Path
for b in (128,256,512,1024,2048):
    h=b//2
    P=[3**i for i in range(b+1)]
    def cut(k):
        L=20+4*((min(k,b-k)+1).bit_length()-1)
        return 1<<(max(0,k-L)) if k>=L else 0
    f=[1]
    for k in range(1,h+1):
        a=[0]+f+[0]
        f=[(a[s]+a[s+1]) if P[s]>cut(k) else 0 for s in range(k+1)]
    g=[int(z>cut(b)) for z in P]
    for k in range(b-1,h,-1):
        g=[(g[s]+g[s+1]) if P[s]>cut(k) else 0 for s in range(k+1)]
    survivors=sum(f[s]*(g[s]+g[s+1]) for s in range(h+1))
    u=int(Path(str(b)+'.txt').read_text())
    assert survivors<=u and 1000*u<=1001*survivors
    if b==2048:assert u*10**33 < 3544*(1<<b)
    print(b,survivors/2**b,u/2**b)
```

### Gröbere Kontrolle bei 2 048 Bit

```python
# Independently upper-bound all first crossings by four copies per k.
b=2048
powers=[3**s for s in range(b+1)]
U=[]
for j in range(b+1):
    if 5*j<=4*b:
        U.append(2**j)
        continue
    f=[1]
    charge=0
    for k in range(1,j+1):
        L=20+(b-j)//4+4*((min(k,j-k)+1).bit_length()-1)
        assert 3**k <= 2**(j+k-L)
        charge+=4*U[j-L+1]
        a=[0]+f+[0]
        lo=max(0,k-L)
        cut=2**lo if k>=L else 0
        from bisect import bisect_right
        s0=bisect_right(powers,cut)
        f=[0]*s0+[x+y for x,y in zip(a[s0:],a[s0+1:])]
    U.append(sum(f)+charge)
print(sum(f)/(1<<b),charge/(1<<b),U[-1]/(1<<b))
assert int(open("2048.txt").read())<=U[-1]
assert 10**33*U[-1]<3544*(1<<b)
```

### Direkte Zählung kleiner Bereiche

```cpp
#include <bits/stdc++.h>
using namespace std;
using U=uint64_t;
U C(U x){ if(x%2==0)return x/2;assert(x<=(UINT64_MAX-1)/3);return 3*x+1;}
int main(){
 for(int b:{10,14,18,22,24}){
  int h=0;U p=1,q=1;
  while(360*p<(360+b)*q){p*=5;q*=4;++h;}
  int N=1<<b,T=2*b*h;
  vector<U> image(N);
  for(int n=1;n<=N;++n){
   U x=n;
   for(int i=0;i<T;++i)x=C(x);
   image[n-1]=x;
  }
  unordered_map<U,int> hist;
  int few3=0,few=0,leaders=0,top=0;
  for(int n=1;n<=N;n++){
   int &a=hist[image[n-1]];
   if(a==0)++leaders;
   if(n>N/2){top+=(a==0);few+=(a<2);few3+=(a<3);}
   ++a;
  }
  assert(leaders==int(hist.size()));
  if(b<=14){
   vector<U> v(N);iota(v.begin(),v.end(),1ULL);
   for(int i=0;i<T;++i){
    for(auto &x:v)x=C(x);
    sort(v.begin(),v.end());v.erase(unique(v.begin(),v.end()),v.end());
   }
   assert(v.size()==hist.size());
   for(auto x:v)assert(hist.count(x));
   if(b==10){
    for(int n=N/2+1;n<=N;n++){
     int partners=0;
     for(int m=1;m<n;m++){
      U x=n,y=m;
      for(int i=0;i<T&&x!=y;i++){x=C(x);y=C(y);}
      partners+=(x==y);
     }
     assert(partners==count(image.begin(),image.begin()+n-1,image[n-1]));
    }
   }
  }
  cout<<b<<" "<<N<<" "<<T<<" "<<leaders<<" "<<top<<" "<<few<<" "<<few3<<endl;
 }
}
```
