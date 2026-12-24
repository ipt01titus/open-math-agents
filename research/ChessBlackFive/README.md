# Schwarz und der fünfte weiße Zug auf die Reihen 5 bis 8

**Teilbeweis ab der Grundstellung.** Schwarz hat eine gemeinsame Verteidigung, die ein Matt bis einschließlich der vierten Landung in jedem Fall verhindert. Sie reicht auch bis einschließlich der fünften Landung, wenn **höchstens zwei der ersten vier Landungen Schlagzüge sind**. Der fünfte Zug darf selbst schlagen. Die weiter unten aufgeführten Zusatzfälle benötigen keine Schlagbedingung.

Eine Landung ist jeder weiße Zug mit Ziel auf den Reihen 5 bis 8, auch ein Zug zwischen zwei solchen Feldern. Ein weißer Rückzug nach e4 zählt nicht. Schwarze Züge zählen nie. Die Zahl der Zwischenzüge ist durch den Beweis nicht beschränkt. Wenn der jeweils garantierte letzte Eintritt ausbleibt, muss Schwarz bis zum Ende der Partie durchhalten.

Die Schachrechnung ist ein externer computergestützter Beweis. Der Beweis der Aufteilung und das Mattbeispiel sind in Lean geprüft. Eine formale Verifikation des C++-Programms gegen die Lean-Regeln steht aus. Die allgemeine Aussage über die fünfte Landung, [R2.H2](https://lefttosolve.com/p/wp-first-move-advantage-in-chess.R2.H2) und der Spielwert von Schach bleiben offen.

## Wie die Fälle zusammenpassen

Schwarz spielt vor der ersten Landung **1…Sc6, 2…d6, 3…Le6, 4…Sf6, 5…Dd7**. Danach pendelt der Turm zwischen a8 und c8. Gegenüber dem [Beweis für vier Landungen](../ChessBlackFour/search/FOUR.md) steht der Springer einen Zug früher auf f6. Das erschwert den direkten Zugriff auf f7. Erst nach der ersten Landung wählt Schwarz die dazu passende geprüfte Fortsetzung. Schwarz muss nie im Voraus erraten, ob Weiß später schlagen wird.

| Erster Eintritt im weißen Zug | Legale Vorgeschichten | Kombinationen aus Vorgeschichte und Eintritt | Davon mit einem Bauern |
| --- | ---: | ---: | ---: |
| 2 | 20 | 24 | 8 |
| 3 | 421 | 1.006 | 319 |
| 4 | 9.354 | 32.221 | 10.036 |
| 5 | 217.800 | 950.672 | 294.353 |

Der erste weiße Zug kann keine Landung sein. Die Tabelle zählt insgesamt **983.923** Kombinationen. Die übrigen Fälle mit späterer erster Landung erfasst der Turmzug in beiden Richtungen. [python-chess](checks/recount.py) reproduziert die [Anzahlen](checks/recount.log) in normalen Brettkoordinaten, einschließlich der Legalität der gemeinsamen Antworten. Die Zählung allein sagt nichts über die Verteidigung nach diesen Zügen aus.

### Ohne Beschränkung der Schlagzahl

* **Die erste Landung erfolgt durch einen Bauern oder den König.** Alle frühen Bauernfälle sind in [pawn_early.cpp](early/pawn_early.cpp) erfasst. Auf den ersten vier weißen Zügen kann der König die fünfte Reihe nicht erreichen. Danach decken die lokalen Prüfungen beide geometrisch möglichen Königseintritte ab.
* **Weiß landet schon im zweiten Zug.** Alle 24 Möglichkeiten bestehen die Prüfung, darunter beide Zugfolgen zu Sg5 und beide zu Dh5. [Schachtests und Erläuterung](early/notes.md) · [Prüfprotokolle der Figuren](checks/pieces.log) · [Bauern](checks/pawn.log).
* **Die erste Landung erfolgt im fünften weißen Zug ohne Schlag.** [turnfive.cpp](optional/turnfive.cpp) deckt 45 von 58 geometrischen Paaren aus Figurentyp und Zielfeld durch 5…Dd7 ab. Die [13 übrigen Paare](optional/turnfive.log) sind dort einzeln aufgeführt.
* **Weiß landet ab dem sechsten Zug.** Beide Turmstellungen decken 53 von 58 Paaren ohne Schlag und alle sieben Schlagmöglichkeiten auf d6 oder h7 ab. Mit dem Turm auf a8 kommen Lh5 und Dh5 hinzu. Das ergibt 60 bzw. 62 von insgesamt 84 geometrischen Paaren. [Methode](optional/OPTIONAL.md) · [Zusatzfälle](optional/EXTRA.md) · [Zählung](optional/counts.log).

Die Zusatzfälle überlappen sich. Die Paarzahlen gewichten weder die Erreichbarkeit noch die Häufigkeit von Stellungen. Die beiden letzten Tabellenprüfungen verwenden englische Figurenbuchstaben. Die Suchprogramme spiegeln die Reihen und vertauschen die Farben. Das Feld a8 hat intern die Nummer 0.

## Was offen bleibt

Ein noch ungedeckter Angriff muss unter den ersten vier Landungen **mindestens dreimal schlagen** und mit einer anderen Figur als Bauer oder König frühestens im dritten weißen Zug beginnen. Für die spätere Turmstellung bleiben bei einem ersten Zug ohne Schlag insbesondere Se5, Sg5 und Sh6 sowie bei Turm c8 auch Lh5 und Dh5. Schläge etwa auf b7, c6, e6 oder f6 erfordern weitere Arbeit. Ein fehlgeschlagener Test einer lokalen Verteidigung ist kein Gegenbeweis gegen die Existenz einer anderen Verteidigung.

[**Beispielpartie und Reparatur**](example/trap.pgn) · [Python-Test](example/trap.py) · [Schachprüfung nach der Reparatur](example/trap.cpp)

In der Beispielpartie sind die fünf Landungen 4.Lb5, 8.Db6, 10.Dxb7, 11.Dxb8+ und 12.Txb8#. Schwarz hat trotz Warnung durch die Dame weiter mit dem Turm gezogen. Nach **8…cxb6** kann Schwarz dagegen alle drei noch nötigen Landungen überstehen. Dieses Beispiel prüft einen Fehler beim Weiterspielen des Pendels. Die neue Strategie wechselt bereits nach der ersten Landung auf eine geprüfte Fortsetzung.

## Warum das Verfahren eine Garantie liefert

### Das Zählen

[Lean](lean/FifthSplit.lean) trennt jede Partie direkt nach der vierten Landung, bevor Schwarz antwortet. `Prefix` zählt die noch ausstehenden Landungen und bereits erfolgten Schläge. `Tail 0` verlangt auch am Trennpunkt Schutz vor Matt. `Tail 1` verlangt zusätzlich Schutz bis zur nächsten Landung. `Split q` verlangt die längere Fortsetzung genau für den garantierten Bereich bis zu `q` Schlägen. Die volle Historie und die offiziellen Remisregeln bleiben Teil des Zustands.

* `base` gewinnt aus jeder solchen Garantie den Schutz bis zur vierten Landung.
* `fifth_iff` beweist `Landings 5 ↔ Split 4`. `missing_cases` präzisiert die Lücke. Um einen Beweis für zwei erlaubte Schläge zu vervollständigen, müssen die Fälle mit drei und vier Schlägen **für dieselbe Anfangsstrategie** abgedeckt sein. Eine beliebige zweite, inkompatible Anfangsstrategie genügt dafür nicht.
* `region13` leitet aus der vollen fünften Stufe den endlichen Index 13 ab. Der offizielle Index ist 11801.
* [FifthExample.lean](lean/FifthExample.lean) prüft in den offiziellen Regeln die konkreten 23 Halbzüge, die genau fünf Landungen und das Matt. Außerdem gibt es zuvor weder ein Spielende noch einen Remisanspruch. Die Alternative 8…cxb6 ist legal und hinterlässt kein Matt. Der weitere Schutz nach dieser Alternative stammt aus der C++-Prüfung.

### Die Schachsuche

1. [prefix.cpp](search/prefix.cpp) behandelt die Züge 3, 4 und 5. Für jede legale weiße Fortsetzung ist ein Erfolg nötig. Schwarz braucht eine legale Antwort oder ein schon erreichtes ungefährliches Ende. In der konkreten Suche muss Schwarz innerhalb der vorgegebenen Suchtiefe ein lokales Zertifikat erreichen oder die letzte geforderte Landung überstanden haben. Der Ablauf der Suchtiefe zählt nie als Erfolg. Das Ignorieren von Remisansprüchen und automatischen Remis kann diese Aufgabe nur erschweren.
2. Im Vollbrettcode kodiert `35` zunächst fünf Landungen mit zwei erlaubten Schlägen. Die Einerstelle zählt die ausstehenden Landungen einschließlich der möglichen fünften. Bei zweistelligen Werten ist die Zehnerstelle die Zahl der noch erlaubten Schläge plus eins. Nach dem dritten Schlag unter den ersten vier Landungen entfällt genau die zusätzliche fünfte. Ist diese Einschränkung nicht mehr erreichbar, genügt der einstellige Restwert. `sub` wird nur bei einer Landung aufgerufen. Ein möglicher En-passant-Schlag auf ein leeres Ziel wird in diesem Zähler vorsichtshalber wie ein stiller Zug behandelt. Die verlangte Verteidigung kann sich dadurch verlängern. Bei der Zugausführung bleibt es ein Schlag.
3. [mix.hpp](search/mix.hpp) prüft denselben Zähler lokal im Modus 0. Das Prüfgebiet enthält alle schwarzen Figuren und ist eine Teilmenge der schwarzen Hälfte. Außerhalb darf Weiß beliebige weitere Figuren haben. Verkleinert Schwarz das Gebiet, kann eine echte Landung ungezählt bleiben. Jede lokal gezählte Landung ist eine echte. Wenn die ersten vier echten Landungen höchstens zwei Schläge enthalten, können auch die darin bis dahin lokal gezählten Züge höchstens zwei enthalten. Ein lokaler Abbruch auf der vierten Landung kann daher keine noch geschuldete fünfte auslassen.
4. Eine teilweise lokale Antwort in `calc` und `actual` deckt die Züge mit Ziel außerhalb des Gebiets durch eine sichere Antwort ab. Für alle nicht lokal zertifizierten Ziele wird die konkrete Stellung weiter durchsucht. Wird das Gebiet nach dem ersten Eintritt um dessen Ziel verkleinert, ist die eingedrungene Figur bereits durch die beliebige Außenbelegung berücksichtigt. Der Vollbrett-Cache vergleicht Brett, Zugrechte, En passant und Restwert. Zugvorschläge beeinflussen nur die Reihenfolge.
5. [late.cpp](search/late.cpp) prüft den Aufbau und beide Stellungen des Pendels. Die [Geometrie](search/fastlocal.hpp) deckt Sprünge, Linien, Bauern, König und Umwandlungen ab. Schwarze Antworten bleiben im Gebiet, berücksichtigen mögliche Blockaden und müssen den König gegen jede Außenbelegung sichern. Das lokale Verfahren verwendet keine Rochade und keinen Doppelschritt und beginnt ohne mögliche gegnerische En-passant-Antwort. Die separat geprüften Doppelschritte in den Zusatzfällen kommen vor, wenn kein weißer Bauer auf Reihe 5 steht.
6. [keep.hpp](search/keep.hpp), [fixed.hpp](search/fixed.hpp) und [adv.hpp](search/adv.hpp) können eine eingedrungene Figur mit Feld und Typ weiterverfolgen. Die Prüfung umfasst deren Abzug, einen Zug innerhalb des Gebiets und den Eintritt einer weiteren Figur. Zieht Weiß außerhalb und bleibt die Figur stehen, kann Schwarz sie in eine geprüfte Folgestellung hinein schlagen oder reversibel zwischen zwei geprüften Stellungen wechseln. Eine Landung im Gebiet senkt das Restbudget. Die jeweils letzte Stellung muss schachfrei sein oder eine legale Abwehr zulassen. Das ergibt eine Induktion über die Zahl der noch zu prüfenden Landungen mit beliebig vielen Zwischenzügen. Die [Grundmethode](../ChessBlackFour/search/README.md) und die [Erweiterung um mögliche Angreifer](optional/OPTIONAL.md) sind separat beschrieben.

Die Programme beweisen durch hinreichende Kriterien nur positive Antworten. Ein negativer Rückgabewert in einem verworfenen Suchzweig muss keine Niederlage sein. Die für das Ergebnis benötigten Gesamtläufe bestehen vollständig.

## Nachprüfen

Im Verzeichnis `research/ChessBlackFive` mit GNU C++17, Bash, Python 3 und dem Paket `chess==1.11.2` ausführen. Die längeren Suchen können mehrere zehn Minuten benötigen. Die Unterläufe lassen sich getrennt starten.

```bash
sha256sum -c SHA256SUMS
bash replay.sh local
bash replay.sh early
bash replay.sh 3
bash replay.sh 4
bash replay.sh 5
```

Der lokale Lauf prüft auch die unabhängigen Anzahlen, das Beispiel und alle lokalen Zusatzfälle. `SANITIZE=1` schaltet den UndefinedBehaviorSanitizer ein. Die drei letzten Läufe verwenden dieselbe Quelldatei mit je einer festen Suchreihenfolge und kontrollieren die [Protokolle](checks/captures.log). Die Schnellprüfungen für den dritten und vierten weißen Zug verwenden in ihrer lokalen Aufstellung auch die frühere Reihenfolge Dd7 vor Sf6. Die ersten drei schwarzen Züge sind in beiden Aufbauten identisch. Eine abweichende Wahl nach dem ersten Eintritt ist zulässig.

Für Lean und Mathlib 4.33.1 mit eingerichtetem `LEAN_PATH` prüft `bash verify.sh` die Abhängigkeiten aus den benachbarten Forschungsordnern und beide neuen Module. `bash verify.sh --full` verwendet die vollständige offizielle Aufgabendatei. Deren offene Hauptaussage ist keine Abhängigkeit der neuen Sätze. [Axiomenberichte zur Aufteilung](checks/FifthSplit.log) · [Axiomenberichte zum Beispiel](checks/FifthExample.log).

