# Nachrechnen der E5-Ergebnisse

Der [Forschungsbericht](Ergebnis.md) erläutert die acht notwendigen weißen Gewinnstellungen und das Kriterium für die feste schwarze Eröffnungsantwort 1…e5.

Die Datei `E5-Forschungsnachweise.tar.xz.b64` enthält die neuen Lean-Quellen, die Zeugen der Zugaufzählung, die Stellungslisten und die Prüfprotokolle. Mit Python 3 lässt sich das Archiv aus dem gespeicherten Dateitext wiederherstellen.

```sh
python3 -c "from pathlib import Path; import base64; p=Path('E5-Forschungsnachweise.tar.xz.b64'); p.with_suffix('').write_bytes(base64.b64decode(p.read_bytes()))"
tar -xf E5-Forschungsnachweise.tar.xz
```

Der SHA-256-Wert des dekodierten Archivs ist `cc424419bfe7312cb559be123045f49b73291bc0110e2a33429ddd09a0ce7216`. Die vorbestehenden Lean-Module und die beiden Zugprogramme sind im [vorherigen Paket](../Schach-96-von-400.zip.b64) enthalten.

In der beweglichen Variante hat Schwarz in allen 265 Prüfstellungen den Zug. Zwei unabhängige Suchen ergaben für jede dieser Stellungen, dass Schwarz innerhalb von sechs eigenen Zügen kein Matt erzwingen kann. Die Prüfungen für die 265 Stellungen mit Weiß am Zug betreffen das getrennte Experiment mit fest vorgegebenem zweitem schwarzen Zug. In keiner der beiden Untersuchungen wurde der unbeschränkte Spielwert der 265 Stellungen bestimmt.
