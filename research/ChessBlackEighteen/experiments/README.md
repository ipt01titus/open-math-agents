# Diagnostische Versuche – keine vollständigen Beweise

Diese Dateien erhalten reproduzierbare Informationen über nicht abgeschlossene Alternativen:

- `Direct-Rxc8-Kd7.log`, `Rxc8Direct*`, `Rxc8Wait*`, `XD*.log`, `XW*.log`: nach Txc8 in den zwei noch offenen Damenfällen Dg4/Dh3 ist …Kd7 eine mögliche Antwort. Direkte und Wartepartitionsversuche (siehe `prepare_rxc8.py`, MODE=1 bzw. 2 des `direct_partition.cpp`). Teilweise PASS, aber mindestens eine offene Fortsetzung. 
- `C6alt*`, `C6Nd7*`, `C6-*-Nd7-*`: alternative Blockaden …Ld7/…Sd7 nach Lxc6 bzw. Dxc6 (MATE durch Txc8, wenn dieser Zug legal ist; siehe `BlockMate.lean` für …Sd7). Die Partitionsläufe sind MODE=5/6 und werden nicht mit den …Kd8-Belegen kombiniert.
- `PawnObs*`, `Bridge*`, `FullBridge*`, `nc6-exact.txt`: frühere offene W5-d5/h5/Dh5-Stellungen mit exakten Zusatzbeobachtungen; `watch18.hpp`, `pawn_observed.cpp`, `exact_bridge.cpp`. Diese Experimente ersetzen keine rekursive Zertifizierung der ursprünglichen Strategie und werden im Abdeckungszähler nicht verwendet.
- `fortress_shell.cpp`, `Shell*`, `charged_mate.cpp`, `early_trade.cpp`, `split_partition.cpp`: explorative alternative Suchmodelle, kein vollständiger H2-Beweis. Fehlende Zeilen, OPEN und auch erfolglose Tests ohne Cutoff bedeuten nicht, dass Weiß eine erzwungene Mattführung besitzt.

Die Dateien `logs/` außerhalb dieses Ordners enthalten auch ursprüngliche OPEN-Zeilen zum Nachweis des exakten Rests. Es werden nur die im Audit positiv zertifizierten Teilmengen beansprucht.
