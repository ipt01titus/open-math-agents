# Mattabwehr bis einschließlich des dritten Schlagzugs

**Forschungszweig von @ipt01titus · 24. Dezember 2026**

**Ergebnis.** Weiß hat aus der Grundstellung eine Strategie, die gegen jede legale Fortsetzung verhindert, dass Weiß vor oder mit dem dritten Schlagzug mattgesetzt wird. Schwarz besitzt ebenfalls eine solche Strategie, einschließlich einer Antwort auf jeden legalen weißen Anfangszug. Die Strategien gelten getrennt. Es zählt jeder Schlagzug beider Farben. Ein Zurückschlagen ist ein weiterer Schlagzug.

Der Nachweis kombiniert einen Lean-Beweis für die dauerhafte Verteidigung mit einer erschöpfenden Eröffnungsprüfung in Python und C++. **Für einen durchgängigen Lean-Beweis fehlen die beiden Eröffnungshypothesen** `Contacts` in [Opening.lean](lean/Opening.lean). Die externen Programme prüfen diese Fälle. Das allgemeine [Problem des Spielwerts](https://lefttosolve.com/p/wp-first-move-advantage-in-chess) bleibt offen.

[Prüfergebnisse](checks/) · [Antworttabelle](experiment/cert.json) · [Drei Beispielpartien](experiment/examples.pgn) · [Zwei Mattfallen beim vierten Schlag](experiment/fourth.pgn)

## Was sich am Brett ändert

Bei ruhigem Verlauf entwickelt Weiß **Sc3, d3, Dd2, e3, Sf3**. Bei mindestens zwei Angriffen auf f2 vor dem dritten eigenen Zug kommt e3 vor Dd2. Danach kann der Turm zwischen h1 und g1 pendeln. Bei Schwarz werden die Reihen gespiegelt. Die Turmzüge wechseln nach einem frühen Kontakt je nach Aufstellung auch mit anderen Wartezügen.

Der Damenzug hält d1 als Fluchtfeld frei. Zugleich steht die Dame nach e3 bereit, auf e3 oder f2 zu schlagen. In der [früheren Mattfalle](../ChessTwoCaptures/experiment/third.pgn) folgte **11…Sxe3 12.dxe3 Dxd1#**. Bei der neuen Zugwahl führt derselbe Angriff bis **11…Sxe3 12.Dxe3 Dxe3+**. Jetzt gibt es vier legale Antworten, nämlich **Kd1, Le2, Lxe3 und fxe3**. Schon eine davon genügt, um ein Matt durch den dritten Schlag auszuschließen.

Der frühe Doppelangriff lässt sich mit Schwarz nachspielen. Nach **1.e4 Sc6 2.Lc4 d6 3.Dh5 e6** blockiert der Bauer die Diagonale des Läufers. Nun ist **4.Dxf7+ Kxf7** legal. Auch nach diesem vorübergehenden Königsausflug greift die Verteidigung.

## Beweis

### 1. Was geprüft wird

Es gilt der [Stufenbegriff](../ChessFirstCapture/lean/Thirty.lean) aus dem ersten Nachweis. Bei verbleibenden null Schlagzügen darf die verteidigende Seite, sofern sie am Zug ist, nicht matt sein. Solange noch Schlagzüge ausstehen, wählt sie einen legalen Zug, während der Gegner alle legalen Züge zur Verfügung hat. Ein Schlag vermindert den Zähler um eins. Das schließt en passant und schlagende Umwandlungen ein. Ein einfacher Bauernzug lässt den Zähler unverändert.

Der Beweis lässt die vollständige Spielgeschichte bestehen. Bei vorzeitigem Ende ist ein Remis oder eigener Gewinn ausreichend. Ein Matt durch den dritten Schlagzug wäre ein Fehlschlag, auch wenn sonst eine Remisgrenze erreicht wäre. Die Verteidigung braucht keinen freiwilligen Remisanspruch. [Certificate.lean](lean/Certificate.lean) begründet den Schluss von lokalen Zugregeln auf die Stufenaussage durch Induktion über die verbleibende Spieldauer nach den Projektregeln.

### 2. Die dauerhafte Verteidigung

In der Darstellung mit Weiß als Verteidiger besteht der geschützte Bereich aus den ersten beiden Reihen und den sechs Feldern b3 bis g3. Vor jedem gegnerischen Zug sind die eigenen Figuren vollständig im Bereich, alle gegnerischen Figuren außerhalb. Die Belegung der 22 Felder und die Anzahl noch ausstehender Schlagzüge bilden einen Tabelleneintrag. Der Gegner hat kein aktives Recht zum Schlagen en passant. Außerhalb darf er seine Figuren beliebig angeordnet haben.

Die [278 Einträge](lean/FortressTable.lean) umfassen zwei Fälle mit drei, 21 mit zwei und 255 mit einem verbleibenden Schlagzug. Mehrere Einträge können dasselbe Brett mit unterschiedlichem Restzähler beschreiben. Die folgende Fallunterscheidung ist vollständig.

1. Bleibt das gegnerische Ziel außerhalb, kann keine eigene Figur geschlagen worden sein. Eine gegnerische Rochade bleibt ebenfalls vollständig außerhalb. Der vorgeschriebene Wartezug führt mit derselben Anzahl ausstehender Schlagzüge wieder in die Tabelle.
2. Dringt eine Figur ein, ist ihr Zielfeld die einzige lokale Änderung. Die Tabelle schließt unerreichbare Zielfelder über die Zuggeometrie aus. Sonst liefert sie einen legalen Schlag der eingedrungenen Figur oder bei einem gegnerischen letzten Schlag einen Nachweis, dass kein Matt vorliegt. Ein Eindringen auf ein leeres Feld verbraucht für sich noch keinen Schlag.
3. Für einen letzten gegnerischen Schlag reicht es, Schach auszuschließen oder eine legale Antwort zu zeigen. Für manche Schachgebote übernimmt diese Aufgabe **Kd1** beziehungsweise **Kd8**. Die Antwort muss dann keine weitere sichere Aufstellung ergeben. Ist der dritte Schlag ein eigener Zug, genügt seine Legalität.

[FortressCheck.lean](lean/FortressCheck.lean) prüft die Tabelle für beide Farben. [Fortress.lean](lean/Fortress.lean) verbindet sie mit den vollständigen Spielregeln. Insbesondere gibt `Fortress.transfer` die Garantie für jeden passenden Eintrag. Der Satz `Fortress.settled` beweist sie für drei Schlagzüge ab der fertigen Grundformation. Der Schluss gilt für beliebig viele zulässige ruhige Züge. Eine feste Suchtiefe für die Gesamtpartie wird nicht vorausgesetzt.

### 3. Von der Grundstellung zu den Tabelleneinträgen

[Approach.lean](lean/Approach.lean) beweist den Übergang bei ausbleibendem Kontakt für beide Zugfolgen. [EarlyContact.lean](lean/EarlyContact.lean) schließt ein Eindringen in den ersten zwei gegnerischen Zügen aus. Der formale Satz `Fortress.Approach.conditional_both` hat genau die verbleibenden frühen Kontakte beider Farben als Voraussetzungen. Gemeint ist der **erste** gegnerische Eintritt auf gegnerischem Zug 3 oder 4 gegen Weiß und Zug 3, 4 oder 5 gegen Schwarz.

Diese endlichen Verzweigungen prüfen zwei Programme. Sie starten beide bei der Grundstellung, verfolgen alle legalen gegnerischen Züge und wählen pro Verteidigerstellung genau eine überprüfte Antwort. Die [Eröffnungsregeln](experiment/opening.json) enthalten 85 verwendete Kombinationen aus Aufstellung, Restzähler und Eintrittsfeld. Bei Frühkontakt auf f2 wird gegebenenfalls [Kxf2 mit Rückkehr des Königs](experiment/f2.py) gespielt. Geschlagen werden darf auch an anderer Stelle, wenn dadurch der dritte Schlagzug erreicht wird.

Jeder Zweig endet mit einem legalen eigenen dritten Schlag, einem gegnerischen dritten Schlag ohne Matt, einer [Übergabe an die Tabelle](experiment/roots.json) oder einer Stellung ohne legalen gegnerischen Zug. Für die letzte Möglichkeit sind Patt und ein eigener Sieg günstig. Die Programme verlängern bei sonstigen Remisgründen die Prüfung vorsorglich über das Ende hinaus. Stellungen mit gleichen legalen Fortsetzungen können deshalb unabhängig von früheren Wiederholungen und Halbzugzähler zusammengefasst werden. Die Zahl der Schläge und die noch vorgesehene Zugfolge gehören zum Zustand. Keine Tiefengrenze darf einen ungeklärten Zweig als Erfolg werten.

| Verteidigung | Geprüfte Stellungen vor gegnerischem Zug | Legale gegnerische Züge | Dritter Schlag durch Gegner | Davon matt |
| --- | ---: | ---: | ---: | ---: |
| Weiß | 10.277 | 293.174 | 3.696 | 0 |
| Schwarz | 119.882 | 3.589.317 | 55.229 | 0 |

Die Angaben betreffen die endliche Prüfung einschließlich der Königsrückkehr. Gezählt werden Übergänge. Dieselbe Partie kann mehrere Übergänge durchlaufen. [Python](checks/by-color.txt) und [C++](checks/crosscheck.txt) kommen bei getrennter Zählung je Farbe exakt auf diese Zahlen. Der [kombinierte Prüflauf](checks/verification.txt) teilt bereits geprüfte Positionen zwischen den Farben und zählt deshalb weniger Übergänge.

**Verbindung der beiden Teile.** Jede Übergabe wird auf Zugrecht, fehlendes en passant, Abwesenheit gegnerischer Figuren im Bereich und Abwesenheit eigener Figuren außerhalb geprüft. Die 65 resultierenden Kombinationen aus Feldbelegung und Zähler kommen alle in der geprüften Tabelle vor. Durch `Fortress.transfer` ist damit jeder solche Zweig abgedeckt. Die Rückwärtsinduktion über die Eröffnungsprüfung gibt die Behauptung für die Grundstellung. Der computergestützte Teil setzt voraus, dass die beiden externen Implementierungen die Schachregeln korrekt ausführen. In Lean selbst werden keine externen Prüfergebnisse als Axiome benutzt.

### 4. Grenze der Strategie

Mit der festen Antworttabelle kann der **vierte Schlagzug** bereits mattsetzen. Im weißen Beispiel folgen **14…g3 15.fxg3 Sxg1 16.Sxg1 Dxf1#**. Die beiden weißen Schlagzüge räumen f2 und f3, sodass der Turm f6 die Dame auf f1 deckt. Die gespiegelte Falle funktioniert auch gegen Schwarz.

[Fourth.lean](lean/Fourth.lean) prüft in beiden Partien die Legalität aller Züge, die exakt vier Schlagzüge, das abschließende Matt und den Ausschluss eines früheren Spielendes oder Remisanspruchs. [fourth.py](experiment/fourth.py) vergleicht jeden Verteidigungszug mit der Strategie. Weiß hätte stattdessen **16.exf4** oder **16.gxf4** spielen und damit die Dame schlagen können. Bei Schwarz sind **16…exf5** und **16…gxf5** möglich. Nach diesen Alternativen führt keine der 34 beziehungsweise 36 legalen Antworten sofort zum Matt. Ob eine andere Strategie den vierten Schlagzug allgemein absichert, bleibt offen.

## Nachprüfen

Die vier Forschungsordner müssen nebeneinander liegen. Die Schachprüfung benötigt Python mit `chess==1.11.2`, Bash und g++ mit C++17. Der optionale Schalter `--compare` zählt beide Farben nochmals getrennt und vergleicht die Ausgaben. Für Lean wird der Mathlib-Cache des Projekts mit Lean 4.33.1 benötigt.

```bash
cd research/ChessThreeCaptures
sha256sum -c SHA256SUMS
bash experiment/test.sh --compare
lake env bash verify.sh
```

[verify.sh](verify.sh) baut die benötigten Vorgängermodule in einem temporären Verzeichnis auf. Die Standardprüfung verwendet wie zuvor gezielte Importe und vergleicht den Aufgabentext mit dem Original. Die Option `--full` verwendet das Original einschließlich des vollständigen Mathlib-Imports. Der offene Satz `main` im Aufgabentext ist keine verwendete Annahme. Der Aufbau der Eröffnung und die Prüfung der Tabelle können mehrere Minuten dauern.

[CheckResults.lean](CheckResults.lean) prüft die ausdrücklichen Voraussetzungen, das Ziel und die Abhängigkeiten. Alle [26 Axiomberichte](checks/results.txt) enthalten ausschließlich `propext`, `Classical.choice` und `Quot.sound`.

Die Aufgabenstellung stammt von @chalu72. Siehe die [Lizenzangaben](../ChessReset118/NOTICE). Die [erste Stufe](../ChessFirstCapture/) und die [zweite Stufe](../ChessTwoCaptures/) sind vollständig in Lean bewiesen. Die Äquivalenz für 30 Schlagzüge ist eine theoretische Obergrenze für die Zahl der Stufen. Die dritte Stufe lässt keine prozentuale Aussage über den Fortschritt zum gesamten Spielwert zu.
