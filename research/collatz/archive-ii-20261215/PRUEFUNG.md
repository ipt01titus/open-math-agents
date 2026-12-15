# Prüfprotokoll vom 15. Dezember 2026

## Umfang und Überschneidungen

Die 22 ursprünglichen Notizen und 17 Skripte wurden nach Aussage, Schrittzählung, Parameterbereich und Abhängigkeiten mit den 18 Dateien von [Archiv I](../meeting-deadlines-20261211/) verglichen. Dort stehen unter anderem eine gewichtete Rangfunktion und die Familie $27648t-10$ im Mittelpunkt. Hier werden vorwiegend numerisch kleinere Starts, die Restklasse 27 modulo 4096 und synchronisierte Blöcke untersucht. Die gemeinsame affine Methode wird nur einmal als Methode gezählt. Insbesondere lassen sich die prozentualen Abdeckungen verschiedener Tests weder addieren noch als unabhängige Wahrscheinlichkeiten multiplizieren.

Zwei doppelte Implementierungen wurden zusammengeführt. Der anfängliche Anstieg importiert das Rückwärtssuchverfahren aus dem Zertifikat für 74 ungerade Schritte. Die Fristen nach Paritätswörtern verwenden die Klassifikation aus dem Zwölf-Schritte-Fenster. Kurze Definitionen der Schrittregel und Prüfungen derselben Vorlage bleiben in einzeln lesbaren Notizen stehen. Mehrere Anwendungen derselben endlichen Rechnung sind keine unabhängigen Bestätigungen.

Die Gleichungen und Beweisgänge wurden auf konsistente Voraussetzungen und Schlussrichtungen durchgesehen. Der [Prüfer](verify.py) kontrolliert die ausführbaren Teile. Eine bestandene Rechnung bestätigt die programmierten Aussagen. Sie kann weder die Vollständigkeit einer mathematischen Fallunterscheidung noch einen zitierten Satz allein sicherstellen.

## Wegweiser durch die Rechnungen

### 1. Wie früh kann eine kleinere Bahn eintreffen?

- [Trefffrist 95](collatz_trefffrist_95.md) und [Exponent 25](collatz_trefffrist_exponent_25.py) gehören zusammen. Die erste Herleitung nutzt eine stärkere Teilbarkeit durch $3^{47}$. Der zweite Nachweis senkt die Bedingung auf $3^{25}$. Der Gegenzeuge zur Potenz 24 widerlegt zugleich jede kleinere Potenz, da die Progressionen ineinander liegen.
- [Beliebige Fristen und der Fall 500](collatz_trefffrist_500_644.md), [Schritte 501 bis 504](collatz_vor_dem_abstieg_644.md) und [Besuchersuche](collatz_besucher_vor_644.py) betreffen dieselbe Konstruktion. Die zweite Notiz verbessert die Untergrenze von 501 auf 505. Die Suche bis 180 bezieht sich auf die Uhr der kleineren Bahn. Nur unter dieser Zusatzbedingung ist 644 als erster Zeitpunkt auf der großen Bahn bewiesen. Für beliebige Besuchsdauern liefert die Verkürzung ab dem letzten kleineren Zustand mindestens 71 ungerade Schritte für einen früheren Treffer.
- [Neun verkürzte Schritte](collatz_meeting_nine.py) behandelt eine andere Progression. [Einzelne Halbierungen](collatz_einzelne_halbierungen.md) schließt frühe Treffen bei langen Wiederholungen von zwei ungeraden Schritten und einer Halbierung aus. [Sechs weitere Schritte](collatz_sechs_schritte.md) legt bei zusätzlicher Kongruenz und $s\ge100$ die genaue gemeinsame Frist $3s+6$ fest.
- [Vergleichsbahnen](collatz_treffzeiten_vergleichsbahn.md) zählt Treffer für das bestimmte Paar $3z-5,z-5$. Die Untergrenze für das Verfehlen fester Fristen gilt für dieses Paar. Andere kleinere Vergleichsstarts können früher eintreffen.

### 2. Welche Rückwege sind erlaubt?

- [74 ungerade Schritte](collatz_74.py) behandelt direkte Treffer, [anfänglicher Anstieg](collatz_initial_ascent.py) erweitert die Betrachtung auf dessen Zielwerte. Die Steigungsprüfung in Verbindung mit dem kleinsten Parameter überträgt die Schranken auf die ganze Progression. [Anstiegsbudget 27](collatz_ascent_27.py) belegt für eine andere Familie die scharfe Grenze $q=110$ unter dem dortigen Budget.
- [Zwei Blöcke](collatz_two_blocks.py) minimiert für $1\le k\le11$ über die erlaubten Ziele und Besucher mit höchstens zwei ungeraden Läufen. [Erster Gipfel](collatz_first_crest.py) untersucht die sechs Einzelwerte $k=2,4,8,16,32,64$. [Erste Halbierung](collatz_erste_halbierung.md) behandelt eine variable, begrenzte Blockzahl. Keine dieser Einschränkungen darf beim Schluss auf beliebige Besucher entfallen.
- [22 Schritte](collatz_single_halving_22.py) zertifiziert 137 082 von 1 048 576 Parameterklassen für $k\ge7$. Zwei Repräsentanten genügen wegen der festen Paritäten und der affinen Abhängigkeit. Die verbleibenden Klassen sind unentschieden. Die Zwischenprodukte passen in vorzeichenbehaftete 64-Bit-Ganzzahlen.

### 3. Was sagen die Dichten aus?

- [Zwölf-Schritte-Fenster](collatz_meeting_window.py) und [Fortsetzung der Paritätswörter](collatz_parity_deadlines.py) arbeiten auf vier Resten modulo 32 mit zusammen 248 832 zugelassenen Klassen. [Die Restklasse 27](collatz_trefffristen_restklasse_27.py) benutzt eine feinere Grundmenge und gewöhnliche Fristen. Die binären Fortsetzungen sind bei festen ternären Resten über den chinesischen Restsatz gleich verteilt. Die Berechnung vergleicht exakte Brüche, die Dezimalausgaben sind gerundet.
- [40 gewöhnliche Schritte](collatz_paritaetswoerter_40.md) betrifft die Gewichtsschwelle des Reduktionsansatzes ab $(3n+1)/2$. Die Anteile unter ungeraden Starts und innerhalb der Klasse 27 haben verschiedene Nenner. Eine Überschreitung der Schwelle und ein Treffen sind verschiedene Ereignisse.
- [Erster Schritt](collatz_first_step_density.py) und [Treffen im zwölften Schritt](collatz_meeting_at_12.py) rechnen mit endlichen Abschneidegrenzen. Die Übertragung auf unbeschränkte Besuchsdauer wird **bedingt** auf die Abschätzung in [Arbeit 177, Abschnitt 8](https://rstation.ai/problems/collatz/papers/177/v1) angegeben. Für die Konzentration auf einer Teilprogression kommt [Arbeit 178, Abschnitt 2](https://rstation.ai/problems/collatz/papers/178/v1) hinzu. Diese externen Argumente wurden nicht im Archiv neu bewiesen.

### 4. Was geschieht nach Schritt 644?

- [Fortsetzung der Progression](collatz_nach_schritt_644.py) liefert $X(t)=B+3^{500}t$ und die Darstellung von Einheiten nach weiteren Halbierungen. [Ausschlüsse](collatz_rueckkehr_nach_644.md) behandelt die Grenzen 405 für Rückkehr und 313 für zwei Uhren. [Endwerte bei fester Schrittzahl](collatz_endwerte_bei_fester_schrittzahl.md) variiert den Startparameter bei festem Ziel. Die Existenz eines passenden Parameters pro Ziel garantiert keine Frist für einen vorgegebenen Start.
- [Rückkehr in 1337 Schritten](collatz_rueckkehr_1337.md), [Zeitskalen](collatz_zeitskala_der_rueckkehr.md) und [Ausnahmen](collatz_ausnahmen_ohne_rueckkehr.md) ergänzen sich. Die Zahl 1337 ist eine erreichbare Zeit auf einer Klasse. Die asymptotische Aussage lässt mindestens $cU^{1/4}$ konvergente Ausnahmen bis $U$ zu. Die obere und untere Schranke betreffen unterschiedliche Skalen.
- [Parameterklassen](collatz_gegenbeispiele_in_parameterklassen.md) überträgt die Vorfahrenschranke von Krasikov und Lagarias auch auf hypothetische Gegenbeispiele. Das liefert eine notwendige Konsequenz ihrer Existenz.

### 5. Synchrone Treffen und Intervalle

- [Synchrone Vergleichsstarts](collatz_synchrone_vergleichsstarts.md) verlangt gleiche Anzahlen ungerader Eingänge. [Kongruenz modulo d](collatz_treffen_modulo_acht.md) lockert diese Bedingung. Die 16 Vertreter für $d=8$ beschreiben das Einzugsgebiet der 1. [Vergleich der Klassenzahlen](collatz_vergleich_der_klassenzahlen.md) untersucht, wie verschiedene Zählerreste zusammenhängen.
- [35 654 Starts](collatz_bloecke_von_35654.md) rechnet die Vorlage für jeden Offset nach. [56 Billionen Starts](collatz_block_56_billionen.md) verwendet die Vollständigkeitsangabe von [Leavens und Vermeulen, Anhang A3, Tabellen 8 bis 10](https://www.cs.ucf.edu/~leavens/tech-reports/ISU/TR92-01/TR.pdf). Die letzte Rekordzeile nennt 1 651 gewöhnliche Schritte für 51 173 735 510 107. Hier wurden die 312 benötigten Restfälle und zusätzliche Kontrollen gerechnet. Die historische Vollsuche wurde nicht wiederholt.
- [Zahl disjunkter Blöcke](collatz_anzahl_disjunkter_bloecke.md) verwendet [Krasikov und Lagarias, Sätze 2.2 und 6.1](https://arxiv.org/abs/math/0205002). Für die Absorption konstanter Verluste ist $\log_2(1{,}7922310)>0{,}841$ wichtig. Die [neue synchrone Zählung](collatz_synchrone_bloecke.md) verlangt einen gemeinsamen Zeitpunkt und benutzt eine eigene endliche Rekursion. Eine separate Gegenrechnung nach der Position des ersten ungeraden Rückschritts lieferte dasselbe Minimum 29 080, erstmals beim Rest 156 085 modulo 531 441.
- [Erste Rückkehr](collatz_erste_rueckkehr.md) minimiert je Starttyp in $1+3^{9826}B$. Die beiden Zahlen 15 574 und 15 575 sind frühestmögliche Zeiten. [Vergleich innerhalb der Progression](collatz_vergleich_in_der_progression.md) schließt bestimmte kleinere Parameter nur bei zwei beschränkten Uhren aus.

### 6. Bedingte Hindernisse

[Zykluslücke](collatz_cycle_gap.py) setzt einen hypothetischen primitiven Zyklus mit Minimum mindestens $2^{71}$ voraus. Die logarithmische Lücke unter 0,248 ergibt keinen Zyklusausschluss.

[Benachbarte Positionen](collatz_position_pairs.py) behandelt ausschließlich einen bestimmten ersten Übergang des multiplikativen Faktors unter 1. Für $k=114208327604$, $p=72057431991$ und $g=k\log 2-p\log 3$ seien $a_r$ die nullbasierten Positionen der ungeraden Eingänge, beginnend mit $r=0$. Vor diesem Übergang gilt $2^{a_r}\le3^r$. Ein ausbleibender Abstieg bei Schritt $k$ erfordert durch die affine Iterationsformel
$$
\sum_{r=0}^{p-1}2^{a_r}/3^r\ge 3n(\exp(g)-1).
$$
Das Programm nennt eine Position maximal, wenn $a_r=\lfloor r\log_2 3\rfloor$. Für $n\ge2^{71}$ erfordert die Ungleichung mindestens 7 063 315 601 benachbarte maximale Paare. Die zweite Rechnung untersucht nur die kombinatorische Punkteschranke bei der eingesetzten Untergrenze für $n$. Sie konstruiert keine entsprechende Gegenbeispielbahn.

## Prüfumfang

Die vier Texte ohne eingebetteten Python-Test sind [einzelne Halbierungen](collatz_einzelne_halbierungen.md), [erste Halbierung](collatz_erste_halbierung.md), [Parameterklassen](collatz_gegenbeispiele_in_parameterklassen.md) und [vor dem Abstieg](collatz_vor_dem_abstieg_644.md). Für den letzten Text existiert zusätzlich der gesonderte Prüfer für Besucher bis 180 Schritte. Die ergänzende Blockzählung bringt den Umfang auf 40 fachliche Dateien. README, Prüfprotokoll und gemeinsamer Prüfer kommen hinzu.
