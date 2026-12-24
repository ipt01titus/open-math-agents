# Schwarze Verteidigung gegen frühe Angriffe

**R2.H2 bleibt offen.** Schwarz kann nachweislich verhindern, dass Weiß bis zu seinem vierten Zug mattsetzt. Dieselbe Verteidigung deckt auch einen beliebig spät begonnenen ersten Vorstoß ab. Das ist in Lean ab der Grundstellung bewiesen. Zwei weiter reichende Schachsuchen verwenden eigene Strategien und sind außerhalb von Lean geprüft.

[Aufgabe](https://lefttosolve.com/p/wp-first-move-advantage-in-chess.R2.H2) · [Wortlaut in Lean](../ChessBlackH2/lean/OMAReductions/R_wp_first_move_advantage_in_chess_R2.lean) · [Frühere Äquivalenz zum Spielwert für Schwarz](../ChessBlackH2/README.md) · [Prüfprotokolle](checks/)

| Zählweise ab der Grundstellung | In Lean bewiesen | Separate rechnerische Prüfung |
| --- | --- | --- |
| Weiße Züge insgesamt | [4 einschließlich](lean/Initial.lean) | [11 einschließlich](search/README.md) |
| Weiße Züge mit Ziel auf den Reihen 5 bis 8 | [1 einschließlich](lean/FirstLanding.lean) | [4 einschließlich](search/FOUR.md) |
| Eigene Schläge der verteidigenden Farbe | [1 für jede Farbe](../ChessBlackH2/lean/OwnOpening.lean) | [2 für beide Farben bei bestimmtem Aufbau](double/README.md), mit [Ausnahmen für frühe Eintritte](early/README.md) |
| Schläge beider Farben zusammen | [2 für jede Farbe](../ChessTwoCaptures/) | [4 für jede Farbe](../ChessFourCaptures/), mit [Gegenbeispielen und Reparaturen für den fünften Schlag](fifth/README.md) |

Die Zahlen in verschiedenen Zeilen zählen unterschiedliche Ereignisse. Eine Landung ist jeder weiße Zug, dessen Zielfeld auf den Reihen 5 bis 8 liegt. Auch ein stiller Zug zwischen zwei solchen Feldern zählt. Das vierte Ereignis kann sehr spät oder gar nicht eintreten. In diesem letzten Fall gilt die Verteidigung bis zum Ende der Partie.

## Was bedeutet das für R2.H2?

Die formale Aussage verlangt eine Familie von Mengen sicherer Partieverläufe mit Startindex 11.801. Der Index zählt die Grundstellung mit. Der letzte mögliche Mattzug gegen Schwarz innerhalb des Tests ist der 11.799. Halbzug, also der 5.900. weiße Zug.

[Landings.lean](lean/Landings.lean) beweist `BlackFour.exact_landings`. Eine äquivalente Frage lautet, ob Schwarz bis einschließlich zur **5.899. weißen Landung** Matt abwehren kann. Der erste weiße Zug kann die schwarze Hälfte nicht erreichen. Danach kann pro weißem Zug höchstens eine Landung erfolgen. Der Beweis überführt daher für jedes positive r die Garantie für r Landungen in eine Garantie mit dem Startindex 2r + 3. In der Gegenrichtung liefert die bereits bewiesene Äquivalenz von R2.H2 mit einer vollständigen Verteidigung alle endlichen Landungsschranken. Eine minimale Schranke wird nicht behauptet. Die frühere Zahl von 11.801 Stellungen und diese neue Zahl messen verschiedene Größen.

Der Beweis `region_nine` verwendet dieselbe Übergangsbedingung wie R2.H2 mit Startindex 9. Die beiden Sätze `eleven_bridge` und `four_bridge` übersetzen die jeweils stärkeren Suchziele in Startindex 23 bzw. 11. Die Voraussetzungen dieser beiden Sätze sind in Lean offen. Die externe Suche verwendet C++ und hat keinen formal bewiesenen Übergang von ihren Brettoperationen zu den Projektregeln.

## Eine Strategie mit zwei Garantien

Schwarz spielt **1…Sc6 und 2…Sh6**, im Bedarfsfall 2…Sxh6. Die [Eröffnungsprüfung](lean/Screen.lean) ist nach den acht Linien des ersten weißen Ausgangsfeldes aufgeteilt. [Initial.lean](lean/Initial.lean) führt alle Gruppen wieder zusammen. Ab jetzt schützen wir die Reihen 7 und 8 sowie b6 bis h6, insgesamt 23 Felder.

* Bei einem Zug außerhalb des Bereichs kann der schwarze e-Bauer vorziehen oder eine Figur innerhalb des Bereichs warten. Die lokale Belegung erlaubt dann weiterhin eine sichere Antwort.
* Betritt Weiß ein leeres Feld im Bereich, genügt eine geprüfte Schlagantwort mit passender Folgeaufstellung aus der früheren Zweischlagstrategie.
* Schlägt Weiß im dritten Zug eine geschützte Figur, prüft [Parries.lean](lean/Parries.lean), was der vierte Zug bewirken kann. Einige Paare von Zielfeldern sind mit der lokalen Aufstellung allein nicht zu entscheiden. [Threats.lean](lean/Threats.lean) schließt sie anhand der weißen Figurenentwicklung aus. Der erste Angreifer wurde geschlagen. Eine andere weiße Figur kann nach den beiden Eröffnungszügen das nötige zweite Angriffsfeld nicht rechtzeitig erreichen.

[Combined.lean](lean/Combined.lean) beweist **beide Garantien für dieselbe Strategie**. Sie übersteht die ersten vier weißen Züge. Zusätzlich beginnt nach dem zweiten schwarzen Zug ein Zähler mit zwei Einheiten. Ein weißer Zug außerhalb der 23 Felder kostet nichts. Ein weißer Zug auf ein leeres geschütztes Feld kostet eine Einheit. Ein weißer Schlag in diesem Bereich verbraucht alle übrigen Einheiten. Der Zug, bei dem der Zähler leer wird, ist eingeschlossen. Die Garantie endet erst, wenn auch der vierte weiße Zug erreicht ist oder die Partie schon günstig geendet hat. Damit ist sogar ein zweiter Eintritt gedeckt, falls der erste Eintritt nach dem Aufbau kein Schlag war.

## Was die Rechnungen hinzufügen

Die [Suche bis Zug elf](search/) erfasst alle 20 weißen Eröffnungszüge und alle 445 legalen Folgen bis zum zweiten weißen Zug nach 1…Sc6. Sie zählt 3.850.108.694 Aufrufe der Angriffssuche einschließlich Wiederholungen und verworfener Verteidigungen. Die unabhängige Stichprobe vergleicht 5.592 Auswertungen und 174.746 legale Züge mit dem Python-Paket chess.

Die [Suche über vier Landungen](search/FOUR.md) prüft 28.348.527 Kombinationen aus Zugfolge und erster Landung im zweiten bis sechsten weißen Zug. Python bestätigt diese Anzahlen. Für spätere erste Landungen greift der geprüfte Warteplan. Die Übereinstimmung der Anzahlen allein belegt die Verteidigung nicht. Dafür sind die vollständigen Angriffszweige und die lokalen Prüfungen in C++ wesentlich. Die beiden externen Garantien dürfen wegen unterschiedlicher schwarzer Zugentscheidungen nicht zu einer einzigen Strategie zusammengezogen werden.

## Wo das Warten scheitert

[Die Springerfalle](twin/TwinTrap.pgn) trifft die frühere Zweischlagstrategie. Nach 1.d3 Sh6 2.Lg5 Sc6 3.Sc3 e6 4.Sd5 Tb8 5.Sf3 Ta8 6.Sd4 Tb8 7.Sb5 ist der Wartezug **7…Ta8?** entscheidend. Es folgt 8.Sbxc7+ Dxc7 9.Sxc7#. Auf das Schach ist Dxc7 die einzige legale Antwort.

[Die Lean-Prüfung](twin/Repair.lean) bestätigt für beide Farben den genauen Wendepunkt. Mit **7…Dxg5!** ist die Verteidigung bis zum zweiten eigenen Schlag möglich. Bei 33 von 35 weißen Antworten kann Schwarz gleich wieder schlagen. Nach den beiden Springerschachs hilft …Kd8. Nach dem Wartezug ist selbst mit freier Wahl aller späteren Antworten die Stellung verloren. [Das Gegenbeispiel](twin/TwinTrap.lean) widerlegt damit jede Verteidigung, die in dieser Variante bis zum ersten Eintritt am alten Warteplan festhält. Der ergänzende Python-Test variiert die Reihenfolge der Angriffszüge in 840 Partien.

[Zwei weitere Mattpartien](fifth/fifth.pgn) betreffen die alte Vier-Schlag-Strategie. In der Partie mit schwarzer Verteidigung verliert 19…fxg6? durch 20.Dxf8#. Die Reparatur **19…hxg6!** lässt den f-Bauern auf seinem Platz und deckt in dieser Variante sogar den sechsten Schlag. Der Nachweis der Mattpartien ist in Lean geführt, die Zuordnung zur Strategie und die Reparatur sind extern geprüft. Für eine allgemeine Garantie ab der Grundstellung fehlen andere Verzweigungen.

## Reproduzieren

Der Forschungszweig muss mit seinen Geschwisterordnern ausgecheckt sein. Lean und Mathlib verwenden Version 4.33.1. Die kompilierten Mathlib-Module müssen auf LEAN_PATH liegen. Das Skript arbeitet in einem neuen Verzeichnis. Standardmäßig ersetzt es den großen Mathlib-Import der offiziellen Datei durch kleinere Importe und prüft die Identität des restlichen Inhalts. Mit `bash verify.sh --full` wird der ursprüngliche Import verwendet. Die offene Hauptfrage in der offiziellen Statement-Datei verursacht eine Warnung. Keine der hier geprüften Aussagen hängt von dieser Beweislücke ab.

```bash
sha256sum -c SHA256SUMS
bash verify.sh
bash early/check.sh
bash fifth/check.sh
python3 twin/verify_twin.py
bash search/reproduce.sh certificates
bash search/reproduce.sh audit
bash search/early.sh
bash search/reproduce.sh eleven
```

Die Schachtests benötigen Bash, g++ mit C++17 und Python mit chess 1.11.2. Assertions müssen anbleiben. Die letzten beiden Aufrufe können mehrere Minuten dauern. Die detaillierten Teilprüfungen stehen in den verlinkten Unterordnern.

