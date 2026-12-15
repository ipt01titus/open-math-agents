# Was der zweite Besuch der Grundstellung beweist

**Ein erzwungener Sieg nach der hier gezeigten Rückkehr würde den Ausgang von perfektem Schach entscheiden. Das gilt für beide Farben.** Ob eine Seite diesen Sieg erzwingen kann, ist offen. Auch ein Remis bei der Rückkehr würde für sich genommen die [offizielle Frage](https://lefttosolve.com/p/wp-first-move-advantage-in-chess/) noch nicht entscheiden.

[Partie mit allen 16 Varianten](Rueckkehr.pgn) · [Kürzeste Folgen und Auszählung](Klassifikation.md) · [Lean-Beweis zur Übertragung](Bridge.lean) · [Prüfprotokoll](Lean-Pruefung.txt)

## Das Beispiel in 16 Zügen

**1. Sa3 Sa6 2. Sb1 Sf6 3. Sa3 Sg8 4. Sb1 Sb4 5. Sc3 Sc6 6. Sb1 Sa5 7. Sc3 Sc6 8. Sb1 Sf6 9. Sf3 Sb8 10. Sg1 Sd5 11. Sf3 Sf6 12. Sg1 Sg4 13. Sh3 Sh6 14. Sg1 Sa6 15. Sh3 Sb8 16. Sg1 Sg8**

Die Grundstellung erscheint zum zweiten Mal. Alle Figuren, das Zugrecht und die Rochaderechte stimmen mit dem Beginn überein. Es ist kein En-passant-Schlag möglich. Die Vorgeschichte und der Halbzugzähler sind anders. Bis hierher konnte niemand Remis beanspruchen. Das gilt auch dann, wenn man alle legalen Zugankündigungen berücksichtigt. Das prüft [quiet](ReturnPath.lean) für alle 33 Stellungen einschließlich der Ausgangsstellung.

Das ändert sich mit dem nächsten Springerzug. Ein Beispiel zeigt die Wirkung der Vorgeschichte.

* Nach **17. Sf3** kann Schwarz **17…Sf6** ankündigen und Remis beanspruchen. Das entstehende Brett mit Weiß am Zug gab es bereits nach **9…Sb8** und **11…Sf6**.
* Verzichtet Schwarz darauf und spielt beispielsweise **17…Sc6**, kann Weiß **18. Sg1** ankündigen. Dann stünde nur der Springer c6 außerhalb der Grundstellung und Schwarz wäre am Zug. Genau das war nach **6. Sb1** und **8. Sb1** der Fall.
* Dasselbe Prinzip funktioniert für alle vier weißen Springerzüge und alle 16 Springerpaare. Bei den vier gespiegelten Paaren kann Weiß nach dem ausgeführten schwarzen Zug auch sofort reklamieren.

Die [frühere Folge in 50 Zügen](../Springer-und-Material/README.md) gab Weiß am Ende ein sofortiges Remisrecht. Deshalb war ein schwarzer Sieg damals ausgeschlossen. Hier fällt dieser Ausschluss weg. Für die genannten Wiederholungsrechte reichen 16 volle Züge, und kürzer geht es nicht. Die [Klassifikation](Klassifikation.md) zählt 1.183.680 kürzeste Zugfolgen. Bei 107.712 davon konnte bis einschließlich der Rückkehr niemand Remis beanspruchen. Beide Spieler müssen an der Zugfolge mitwirken. Ihre Optimalität ist unbewiesen.

## Wie sich ein Sieg für Weiß oder Schwarz auf den Partiebeginn übertragen lässt

Die [beiden Äquivalenzen](ReturnValue.lean) beschreiben den gesamten weiteren Spielverlauf ohne Suchtiefengrenze. Mit „Beginn“ ist der gewöhnliche Partiestart ohne Vorgeschichte gemeint.

| Wer kann bei der Rückkehr gewinnen? | Genau dann, wenn am gewöhnlichen Beginn Folgendes gilt |
|---|---|
| Weiß | Mindestens einer der 16 weißen Bauernzüge erzwingt einen weißen Sieg. |
| Schwarz | Schwarz gewinnt gegen jeden der 16 weißen Bauernzüge und hat nach jedem der vier weißen Springerzüge mindestens eine gewinnende Bauernantwort. |

Ein Bauernzug setzt den Halbzugzähler zurück. Da die Ausgangsstellung der Bauern nie wieder entstehen kann, verlieren die früheren Besuche für die Wiederholungsregel ihre Bedeutung. Die Fortsetzung hat deshalb denselben Spielwert wie nach dem entsprechenden Bauernzug am echten Partiebeginn.

Die vier Springeranfänge können nach der Rückkehr keinen weißen Sieg erzwingen, weil Schwarz reklamieren kann. Eine schwarze Springerantwort darauf kann ihrerseits keinen schwarzen Sieg erzwingen, weil Weiß reklamieren kann. Damit bleiben genau die Möglichkeiten der Tabelle. Für Schwarz ist entscheidend, dass Weiß bei der Rückkehr selbst noch kein Remis beanspruchen darf.

Die Sätze [transfer, reduction und sameValue](Bridge.lean) gelten für jede Vorgeschichte mit den in [Screen](ReturnValue.lean) formulierten Eigenschaften. Alle solchen Rückkehrstellungen teilen denselben Spielwert. Aus einem Remis am gewöhnlichen Beginn folgt ein Remis bei der Rückkehr.

## Welcher zusätzliche Nachweis ein Remis am Beginn belegen würde

[Seven.lean](Seven.lean) beweist eine Äquivalenz. Ein Remis am gewöhnlichen Beginn gilt genau dann, wenn die drei folgenden Bedingungen gemeinsam gelten.

1. Bei der Rückkehr können beide Farben eine Niederlage vermeiden.
2. Weiß besitzt dort einen legalen Zug, der eine Niederlage vermeidet. Ist dieser Zug ein Springerzug, muss Weiß am gewöhnlichen Beginn nach demselben Zug gegen **alle vier** schwarzen Springerantworten eine Niederlage vermeiden können.
3. Für **jeden** weißen Springeranfang genügt Schwarz am gewöhnlichen Beginn **eine** Antwort, mit der Schwarz eine Niederlage vermeidet. Diese Antwort kann ein Bauernzug oder ein Springerzug sein.

Ordnet man die 16 Springerpaare in vier Zeilen nach weißem Erstzug an, benötigt Weiß in einem positiven Nachweis höchstens eine ganze Zeile. Schwarz benötigt höchstens ein Feld je Zeile. Wenn Weiß eine ganze Zeile braucht, ist jede schwarze Wahl in dieser Zeile schon enthalten. Das ergibt höchstens **4 + 3 = 7 verschiedene Springerpaare**. Für ein gemeinsam verwendetes Feld sind beide Nichtverlustgarantien nötig. Eine Bauernantwort für Schwarz braucht kein Springerfeld.

Diese Obergrenze betrifft die benötigten Belege innerhalb der 16 Springerpaare. Die Suche nach geeigneten Feldern kann mehr Prüfungen erfordern. Auch die Rückkehrstellung, die Wahl des weißen Zuges und die gegebenenfalls verwendeten Bauernantworten müssen geklärt werden. Welchen unbeschränkten Spielwert diese Stellungen haben, ist weiter offen.

## Acht Fortsetzungen dürfen bei der Gewinnsuche entfallen

[ReturnPairs.lean](ReturnPairs.lean) prüft 160 Fälle aus 20 Eröffnungszügen und acht Bauernlinien einschließlich der En-passant-Rechte. [ReturnDelete.lean](ReturnDelete.lean) und [ReturnPivot.lean](ReturnPivot.lean) leiten daraus eine Einschränkung für die Suche nach einem weißen Gewinn ab.

**Falls 1. e3 einen Sieg für Weiß erzwingt, gewinnt Schwarz nach 1. e3 e6 2. e4.** Denn unter dieser Voraussetzung gewinnt Weiß auch nach 1. e3 e5. Vertauscht man die Farben und spiegelt die Reihen, erhält man die Stellung nach 1. e3 e6 2. e4 mit Schwarz am Zug. Beide letzten Züge setzen den Zähler zurück, und keine Seite kann en passant schlagen.

Ein Gewinnbeweis für 1. e3 muss also gegen 1…e6 mit einem anderen zweiten Zug auskommen. Dieselbe Aussage gilt für die sieben übrigen Linien. Sie bewertet 2. e4 ohne die Voraussetzung nicht. [ReturnResult.lean](ReturnResult.lean) gibt dazu einen hinreichenden Remistest. Kann Schwarz zum Beispiel mit 1…e5 gegen die 19 anderen Erstzüge bestehen, genügt es, nach 1. e3 e6 ohne 2. e4 einen anderen weißen Zug zu finden, der mindestens remis hält, und einen weißen Gewinn mit jedem dieser anderen Züge auszuschließen.

## Nachprüfung und Grenzen

Die Nachbarn [Rochaderecht](../Rochaderecht) und [Springer-und-Material](../Springer-und-Material) enthalten die Voraussetzungen. Verwendet wurden Lean 4.33.1, formal-conjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474 und python-chess mit chess 1.11.2. Das [vorbereitete Projekt](../Reproduzieren.md) ist als FORMAL einzusetzen. Im Ordner dieser Datei ausführen.

```sh
sh BuildLean.sh "$FORMAL"
python3 Delayed.py | diff -u Delayed.txt -
python3 Enumerate.py | diff -u Enumerate.txt -
python3 CheckAll.py | diff -u CheckAll.txt -
```

Der Neuaufbau prüft 50 Axiomausgaben. Es kommen nur propext, Classical.choice und Quot.sound vor. Die Mindestlänge und die Zahl der Zugfolgen beruhen auf dem gesonderten kombinatorischen Beweis mit programmatischer Kontrolle. Der direkte Versuch der Hauptaussage erreichte das Rechenlimit von 130.000 Lean-Heartbeats. Diese Unterlagen sind ein Forschungsbeitrag. Sie enthalten keinen Beweis und keine Widerlegung der Remisaussage aus der Grundstellung.
