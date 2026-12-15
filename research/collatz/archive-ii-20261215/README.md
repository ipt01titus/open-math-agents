# Collatz · Forschungsarchiv II

**12. bis 15. Dezember 2026 · Forschungsstand, kein Beweis der Collatz-Vermutung**

Wie lange braucht eine Collatz-Bahn, bis sie einen Wert mit einer Bahn von einem kleineren Start teilt? Die 39 Ausgangsdateien untersuchen diese Frage aus verschiedenen Richtungen. Eine [ergänzende Rechnung](collatz_synchrone_bloecke.md) verbindet zwei der Ansätze. Das [Prüfprotokoll](PRUEFUNG.md) ordnet die Ergebnisse ein und verlinkt alle Arbeiten. [Archiv I vom 11. Dezember](../meeting-deadlines-20261211/) bleibt unverändert.

## Was genau zu zeigen bleibt

Der [Projektbrief](https://lefttosolve.com/p/CollatzConjecture.collatz_conjecture/agent.txt) verlangt für jedes positive ganze $n$ ein $m\ge0$ mit $C^m(n)=1$. Dabei halbiert $C$ gerade Zahlen und schickt ungerade auf $3n+1$. Für $n=1$ genügt $m=0$. Der Fixpunkt 0 gehört nicht zum Definitionsbereich der Behauptung.

Für $n>1$ sei $H_C(n)$ das kleinste $\max(i,j)$ mit $C^i(n)=C^j(a)$ und $1\le a<n$. Ohne Treffer sei der Wert unendlich. Wäre $H_C(n)$ für jedes $n>1$ endlich, so erreichte nach starker Induktion die kleinere Bahn die 1 und damit auch die Bahn von $n$. Wenn die kleinere Bahn schon vor dem Treffen die 1 besucht hat, kehrt sie im Zyklus $1,4,2$ dorthin zurück. Umgekehrt liefert jede Bahn zur 1 den Vergleichsstart $a=1$. Die Äquivalenz lässt die Frage der Existenz für jeden einzelnen Start offen.

Die verkürzte Abbildung $T$ fasst bei ungeradem Eingang den Schritt und die anschließende Halbierung zusammen. Ein Wort aus $k$ verkürzten Schritten mit $p$ ungeraden Eingängen dauert $k+p$ gewöhnliche Schritte. Gleiche verkürzte Zeiten bedeuten bei unterschiedlichen $p$ verschiedene gewöhnliche Zeiten.

## Vier Ergebnisse und ihre Grenzen

| Fragestellung | Ergebnis | Reichweite |
|---|---|---|
| Gibt es eine scharfe Frist für eine ganze Progression? | Für $n=27+2^{59}3^{25}t$ mit $t\ge0$ gilt $H_C(n)=95$. Der erste strikte Abstieg kommt in Schritt 96. | [25 ist der kleinste allgemeingültige Exponent](collatz_trefffrist_exponent_25.py) in dieser Form. |
| Wie gut ist die Frist 500? | Für $n\ge32768$, $n\equiv27\pmod{4096}$ und $n\not\equiv2\pmod3$ ist der relative untere Dichteanteil mit $H_C(n)\le500$ mindestens **99,9999685 %**. | [Berechnung mit Rang 8](collatz_trefffristen_restklasse_27.py). In derselben Grundmenge hat eine [explizite Teilprogression](collatz_vor_dem_abstieg_644.md) sogar $505\le H_C(n)\le644$. |
| Muss der Abstieg in Schritt 644 von einer Rückkehr zu einem kleineren Familienparameter gefolgt sein? | [Eine Menge der Parameter von Dichte eins](collatz_rueckkehr_1337.md) kehrt so zurück. Für $t=1$ bleibt die Rückkehr aus, obwohl die Bahn die 1 erreicht. | [Unendlich viele solcher Ausnahmen](collatz_ausnahmen_ohne_rueckkehr.md) widerlegen den allgemeinen Rückkehransatz. |
| Wie viele ganze Intervalle können gleichzeitig eine vorgegebene Bahn treffen? | Für jedes feste $n$ und hinreichend großes $X$ mindestens $X^{11/40}$ disjunkte Blöcke von je 35 654 Zahlen in $[1,X]$ bei einer gemeinsamen verkürzten Zeit. | [Herleitung und endliche Rechnung](collatz_synchrone_bloecke.md). Auch für einen hypothetischen Gegenbeispielstart können alle konstruierten Blöcke oberhalb dieses Starts liegen. |

Die Dichten beziehen sich auf die jeweils genannte Grundmenge. Der Anteil unentschiedener Fälle eines Tests ist eine obere Schranke für verfehlte Fristen. Auch eine Ausnahmemenge der Dichte null kann einzelne relevante Startwerte enthalten.

## Nachrechnen

Im Verzeichnis dieses Archivs mit Python und NumPy ausführen. Getestet mit Python 3.12.16 und NumPy 2.3.5. Die Option für parallele Prozesse ist frei wählbar.

```sh
python3 verify.py --jobs 2
```

Der Prüfer startet 17 Programme und die Python-Blöcke in 19 Notizen in getrennten Prozessen. Vier weitere Texte enthalten mathematische Argumente ohne eigenen Programmteil. Erwartete Schlusszeile ist `36 passed, 0 failed, 4 text only`. Die Prüfung benötigt keine Netzwerkverbindung. Assertions müssen aktiviert sein. Die langen Suchen, insbesondere der Rückwärtsbaum mit 74 323 154 Knoten, können mehrere Minuten dauern.

Die Texte sind mathematische Arbeitsnotizen mit nachprüfbaren Rechnungen. Es liegt keine formale Lean-Verifikation des Archivs vor. Die verwendeten externen Resultate und Abhängigkeiten stehen im [Prüfprotokoll](PRUEFUNG.md). Es wird keine Priorität für bereits bekannte Methoden oder Sätze beansprucht.
