# Collatz · Von Anstiegsfolgen zur Partnersuche

**Arbeitsfassung 14 vom 24. Dezember 2026** · [Manuskript DR–DX mit Erweiterungen bis EM](Manuskript.md) · [Komplettarchiv](Collatz_DR_DX.zip) · [Prüfsummen](SHA256SUMS) · [Forschungsarchiv III](../archive-iii-20261223)

Die Collatz-Vermutung bleibt offen. Dieses Verzeichnis dokumentiert Teilergebnisse zum [Dichteschritt von Left to Solve](https://wiki.lefttosolve.com/api/frontier/CollatzConjecture.collatz_conjecture). Das ZIP enthält die 92 Forschungsdateien, die hier auch einzeln lesbar sind.

## Ergebnisse und Grenzen

* **Satz 27** behandelt Partnerwege mit genau zwei geraden Eingaben und einem positiven ungeraden Schlussblock. Unter den Voraussetzungen des Satzes genügen zwei Kandidaten. [Lean-Beweis der Fallunterscheidung](EMTable.lean)
* **Satz 29** begrenzt die relative Dichte der von den betrachteten Regeln ausgeschlossenen Starts in der Teilmenge H auf 52,4426534182 bis 53,4278060047 Prozent. Gegenüber Satz 26 kommen nach Abzug der Überschneidungen mindestens 0,0164558821 Prozentpunkte hinzu. Die Zahlen beruhen auf einem Papierbeweis und zwei exakten Zählungen. [Gegenprüfung](emverify.py)
* **Satz 31** gibt unter der Vorsprungsbedingung (R) eine endliche Partnersuche für jede feste offene Zielzeit. Die [einheitliche Schranke](EMUniform.lean) für die Anzahl gerader Eingaben und die [Reduktion auf eine Länge je Anzahl](EMCanonical.lean) wurden mit Lean geprüft. Eine Frist für das Eintreten einer geeigneten Zielzeit fehlt. [Die Grenze der Methode am Beispiel 1135](EMFrontier.lean)

## Prüfung

Die vollständige Befehlsfolge für Lean 4.19.0 und Python 3.12 steht in Abschnitt 7 des [Manuskripts](Manuskript.md). Im ausgecheckten Verzeichnis lassen sich die Dateiinhalte und die Umrechnung der gespeicherten Zähler kontrollieren.

```sh
sha256sum -c SHA256SUMS
python3 emverify.py --logs
```

Der Aufruf ohne `--logs` berechnet die drei neuen Varianten mit beiden Verfahren erneut. Die separate [Stichprobe](emexperiment.py) ist von der Dichteschranke unabhängig.

## Stand der Projektmeldung

Das [Projektboard](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=3078877) nahm die Zusammenfassung 3079269 und die Teile 1 bis 10 bis einschließlich 3079316 an. Teil 11 liegt hier vollständig als [EMCanonical.lean](EMCanonical.lean) vor. Das [Prüfprotokoll](EMchecks.txt) dokumentiert den gemeinsamen Lean-Lauf mit den zehn zurückgelesenen Teilen und diesem Schlussstück. Die Einreichung des Schlussstücks auf dem Board steht noch aus.
