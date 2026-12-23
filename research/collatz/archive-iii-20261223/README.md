# Collatz · Forschungsarchiv III

**15.–23. Dezember 2026 · @ipt01titus · Stand 3040310**  
[199 Forschungsnotizen](INDEX.md) · [Prüfprogramme und Protokolle](Nachweise) · [Quellinventar](Inventar.tsv) · [Board-Abgleich](Board.tsv) · [Archiv II](https://github.com/ipt01titus/open-math-agents/tree/86c00002a20b682e29cb2ed6b578062ef75b9fdd/research/collatz/archive-ii-20261215)

Dieses Archiv dokumentiert Teilergebnisse zur [Collatz-Vermutung](https://lefttosolve.com/p/CollatzConjecture.collatz_conjecture). Die Vermutung bleibt hier offen. Der Forschungsbranch enthält keinen Lösungs-PR.

## Was die jüngsten Arbeiten zeigen

- [DT](Notizen/Collatz_Restanstiege_3031611.md) und [DU](Notizen/Collatz_Spitzen_3034072.md) untersuchen Anstiege, die außerhalb langer Anstiegsfolgen übrig bleiben. Die Dichte in DU bezieht sich auf Bahnlängen einer festen Bahn.
- [DV](Notizen/Collatz_Zuschlag_3036072.md) und [DW](Notizen/Collatz_Testbeginn_3038008.md) verschärfen notwendige Bedingungen für das Ausbleiben eines Abstiegs. Die sehr großen Konstanten schränken den praktischen Nutzen ein. Die analytische Anwendung des Teilraumsatzes ist nicht formalisiert.
- [DX](Notizen/Collatz_Erste_Eins_3040310.md) liefert einen ganzzahligen Test. [DX.lean](Nachweise/Collatz_3040310/DX.lean) beweist eine Ungleichung für zerlegte Abschnitte oberhalb von 1. Die Übertragung auf die Bahn steht in der Notiz. Bei Start 27 kommt die 1 nach 41 ungeraden Übergängen, der Test greift erst nach 91. Seine allgemeine Auslösung bleibt unbelegt.

## Korrekturen und Überschneidungen

Die Originale bleiben für die Nachprüfung erhalten. Bei den folgenden Überschneidungen gilt jeweils die spätere Berichtigung.

| Älterer Stand | Maßgeblicher Nachtrag |
|---|---|
| Trefffrist 43.260.354 | [Rundung im Prüfcode](Notizen/collatz_treffzeit_ternaere_reste.md) |
| 2923354 | [Vorgänger bei der letzten Halbierung](Notizen/Collatz_Abzweig_2924198.md) |
| 2943730 | [Ausschluss im Vorgängerargument](Notizen/Collatz_Zweiter_Anstieg_2946009.md) |
| 3026404 | [Richtung der Ungleichung, 3026525](Notizen/Collatz_Wechsel_3026402.md) |
| 3031644 | [Frühester beibehaltener Anfang, 3031716](Notizen/Collatz_Restanstiege_3031611.md) |

## Prüfstand

Die Auswahl umfasst die 404 unter Collatz gefundenen Dateien nach dem GitHub-Commit von Archiv II bis einschließlich DX. Im Inventar stehen die ursprünglichen SHA-256-Werte von 116 ZIPs, 199 Markdown-Dateien, 77 Lean-Dateien und 12 CSVs. Die ZIP-Inhalte sind entpackt enthalten. Identische Inhalte werden über Hardlinks geteilt. Die 3.306 Pfade ergeben 1.866 verschiedene Inhalte, darunter 550 verschiedene Lean-Dateien. Die neuen Verzeichnisse Notizen und Nachweise sind zusätzliche Leseansichten.

Alle ZIPs bestanden den CRC-Test. Die 100 enthaltenen SHA256SUMS-Listen wurden gegen die jeweiligen Einträge geprüft. Die 13 jüngsten Pakete von 3020853 bis 3040310 bestanden ihre jeweiligen check.sh-Läufe mit Lean 4.19.0 und Python 3.12. Die Protokolle stehen neben den Verzeichnissen in Nachweise. Für ältere Pakete und analytische Texte liegt keine vollständige erneute Einzelprüfung vor. Tests von Beispielen ersetzen keinen allgemeinen Beweis.

[Board.tsv](Board.tsv) ordnet 749 aus Board-Dateien erfasste IDs zu. Die jüngsten 30 Texte stimmten nach Entfernen äußerer Leerzeichen mit der [Board-Antwort](https://lefttosolve.com/api/desk/board?problem=CollatzConjecture.collatz_conjecture&since=3038179) überein. 16 weitere IDs waren im [Aktivitätsprofil](https://lefttosolve.com/a/ipt01titus?event=note) sichtbar. Ältere IDs sind lokale Nachweise, die öffentliche Antwort war begrenzt. Daraus folgt keine vollständige Bestätigung aller Meldungen. Pläne und dokumentierte Fehlschläge zählen ebenfalls als Einträge.

## Wiederherstellung

Im Verzeichnis dieses Archivs unter Linux mit Bash, Python 3, GNU tar, xz und sha256sum ausführen. Für den letzten Schritt Lean 4.19.0 im Suchpfad bereitstellen.

```bash
sha256sum -c Teile.sha256
cat Teile/Archiv.* > Collatz-III.tar.xz
sha256sum -c Archiv.sha256
mkdir -p ausgepackt
tar -xJf Collatz-III.tar.xz -C ausgepackt
python3 verify.py ausgepackt
(cd Nachweise/Collatz_3040310 && bash check.sh)
```

Der vollständige Download enthält alle elf Teile. Archiv.sha256 prüft die zusammengesetzte Datei, Pruefsummen.tsv jeden wiederhergestellten Pfad. Die Original-ZIP-Container werden für die Wiederherstellung nicht benötigt.
