# Hinweise zur Reproduktion

- Die gezielten Mathlib-Importe müssen die Module `Mathlib.Algebra.BigOperators.Group.Finset.Piecewise` und `Mathlib.Data.Fintype.BigOperators` enthalten, damit die Summenlemmata `Finset.sum_ite_eq'` und `Fintype.sum_prod_type` zur Verfügung stehen.
- Beim Aufruf von `dead_of_material_le_two` erschließt Lean die Stellung aus dem Beweis von `Valid p`. Ein explizites erstes Argument `p` führt zu einem Typfehler. Der korrigierte Aufruf steht im Beweis von `squeeze`.
- Die großen endlichen Zugprüfungen in `ChessResetOpening` verwenden `decide +kernel`. Ein erster Versuch mit gewöhnlichem `decide` wurde bei gleichzeitig laufenden großen Builds beendet. Der vollständige Lauf mit den gezielten Importen und seriell gebauten Modulen war erfolgreich.
