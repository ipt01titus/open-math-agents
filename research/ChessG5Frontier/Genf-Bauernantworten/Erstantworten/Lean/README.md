# Lean-Belege zu den Erstantworten

**Weiß kann in mindestens 96 der 400 Stellungen nach je einem Zug mindestens ein Remis erzwingen.** Die 96 Stellungen müssen sich auf mehrere weiße Erstzüge verteilen. Ob es einen einzigen Erstzug gibt, der gegen alle 20 schwarzen Antworten hält, bleibt offen. Der [Forschungsbericht](../README.md) beschreibt die Frage und die Folgerungen.

## Was die Beweise abdecken

| Dateien | Ergebnis |
|---|---|
| [DualValue](DualValue.lean), [DualCount](DualCount.lean) | Beziehungen zwischen 160 Stellungspaaren und eine Auswahl von 96 verschiedenen Brettern, auf denen Weiß halten kann |
| [DualBook](DualBook.lean), [DualPatch](DualPatch.lean) | Notwendige Bedingungen für schwarze Gewinnpläne und ein Kriterium für eine Verteidigung mit Ausnahmen |
| [Rows](Rows.lean), [Product](Product.lean) | Höchstens 12¹² · 20⁸ der 20²⁰ schwarzen Erstantworttabellen können gegen jeden weißen Beginn gewinnen |
| [Threshold](Threshold.lean) | Die Untergrenze von 96 steigt, wenn weiße Erstzüge gegen alle 20 Antworten halten |
| [KnightExit](KnightExit.lean), [KnightCriterion](KnightCriterion.lean) | Bedingungen für Gewinnstrategien nach Springerzügen und für ein Remis aus der Grundstellung |
| [MirrorFive](MirrorFive.lean) | Konkrete Widerlegungen einer festgelegten Spiegelstrategie auf allen acht Linien |

In `ChessReplyRows.improved` zählt F die Bauernlinien, auf denen mindestens ein weißer Eröffnungszug hält. D zählt die haltenden weißen Doppelschritte und N die haltenden Springerzüge. Damit halten mindestens **96 + 8F + 12(D + N)** Stellungen. Die weitergehende kombinatorische Rechnung im Forschungsbericht wird dort gesondert begründet.

Der [Text zum Doppelschritt](Doppelzug.md) zählt, wie viele Tabellen bereits eine einzelne Familie von Bedingungen verletzt. Die stärkere Obergrenze von 0,2176782336 % in `ChessReplyRows.fraction` betrifft alle vollständig gewinnenden Tabellen. Keiner der beiden Anteile ist eine Gewinnwahrscheinlichkeit. Die [Spiegelsuche](Spiegelung.md) unterscheidet die in Lean belegten Gewinnvarianten von den mit separaten Programmen ermittelten Anzahlen und Mindestwerten.

## Prüfung wiederholen

Den Forschungszweig mit den drei Verzeichnissen [Rochaderecht](../../Rochaderecht), [Springer-und-Material](../../Springer-und-Material) und [Springer-Rueckkehr-32](../../Springer-Rueckkehr-32) auschecken. FORMAL bezeichnet den absoluten Pfad zur vorbereiteten Arbeitskopie von formal-conjectures mit installierten Lake-Abhängigkeiten und Mathlib-Cache. In diesem Ordner ausführen.

```sh
sh BuildLean.sh "$FORMAL"
```

Das [Skript](BuildLean.sh) kompiliert 18 frühere Module und die zehn Dateien dieses Ordners in einem temporären Verzeichnis. Es behandelt Warnungen als Fehler und vergleicht die 51 Ausgaben von `#print axioms` mit [Lean-Pruefung.txt](Lean-Pruefung.txt). Zur Prüfung der Lean-Dateien sind weder eine Schachengine noch die ergänzenden Zählprogramme erforderlich.

| Komponente | Geprüfter Stand |
|---|---|
| Lean | 4.33.1 |
| formal-conjectures | `9097e2f90e66d2f6244209cb1c07f7120d17ec53` |
| Mathlib | `0df444a360eaa60ab8c11dca51a86af692955474` |
