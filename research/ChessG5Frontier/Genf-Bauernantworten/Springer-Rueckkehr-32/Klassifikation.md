# Kürzeste Rückkehr mit aufgeschobenem Remisanspruch

**Die Mindestlänge beträgt 32 Halbzüge. Genau 1.183.680 geordnete Zugfolgen erreichen sie.** Gespiegelt oder in anderer Reihenfolge gespielte Züge zählen getrennt. Es handelt sich um kooperativ erreichbare Spielverläufe. Keine Partei muss bei optimalem Spiel daran mitwirken.

## Welche Rückkehr wird gezählt?

Aus der normalen Grundstellung erreicht man dieselbe Figurenaufstellung mit Weiß am Zug, allen Rochaderechten und ohne En-passant-Möglichkeit. Der Halbzugzähler beträgt höchstens 96. Keiner hat unterwegs Remis beansprucht und die Partie ist noch nicht automatisch beendet. Die Rückkehr erfüllt alle folgenden Bedingungen.

1. Weiß kann weder sofort noch durch Ankündigung eines Zuges Remis beanspruchen.
2. Nach jedem der vier möglichen weißen Springerzüge kann Schwarz durch Ankündigung einer Antwort wegen dreimaligen Auftretens derselben Stellung Remis beanspruchen.
3. Spielt Schwarz stattdessen einen beliebigen der vier Springerzüge, kann Weiß in jedem der 16 Fälle sofort oder durch Ankündigung eines Zuges wegen dreimaligen Auftretens derselben Stellung Remis beanspruchen.

Für die Wiederholung sind Aufstellung, Zugrecht, Rochaderechte und relevante En-passant-Möglichkeiten maßgeblich. Das dritte Auftreten einer Stellung erlaubt eine Reklamation. Erst beim fünften Auftreten endet die Partie automatisch remis. Die Zählergrenze stellt sicher, dass auch nach drei weiteren Halbzügen die 50-Züge-Regel keine Rolle spielt.

## Warum mindestens 32 Halbzüge nötig sind

Keine Figur kann geschlagen worden sein, da die Figurenanzahl nie steigt. Kein Bauer kann gezogen haben, da alle wieder auf ihren Ausgangsfeldern stehen müssen und sich nicht zurückbewegen können. Die vollständigen Rochaderechte schließen Königszüge und Turmzüge aus. Die Läufer bleiben hinter den Bauern eingeschlossen. Die Damen haben ebenfalls keinen Ausweg. Es haben also nur Springer gezogen.

Wir schreiben $O$ für die jeweilige Heimatstellung der beiden Springer, $W_i$ für eine der vier weißen Aufstellungen nach einem ersten Springerzug und $B_j$ für eine der vier schwarzen. Ein Springerzug wechselt die Feldfarbe. Die Parität der Anzahl eigener Springer auf hellen Feldern wechselt daher mit jedem eigenen Zug. Eine Aufstellung $W_i$ kann nur nach einer ungeraden Zahl weißer Züge auftreten, $B_j$ nur nach einer ungeraden Zahl schwarzer Züge.

Ein angekündigter schwarzer Zug zum dritten Auftreten einer Stellung darf weder eine Figur schlagen noch einen Bauern bewegen. Er muss aus der schwarzen Heimatstellung zu einem $B_j$ führen. Beide früheren Vorkommen der angekündigten Stellung $(W_i,B_j)$ mit Weiß am Zug liegen in der Rückkehrfolge. Für jedes der vier $i$ braucht man also zwei verschiedene ungerade Zugnummern, jeweils nach dem schwarzen Zug. Die achte ungerade Nummer ist 15. Zur Heimkehr ist mindestens noch der 16. weiße und der 16. schwarze Zug nötig.

## Was bei Gleichheit erzwungen ist

Nach genau 16 vollen Zügen gibt es nur acht ungerade Zugnummern. Nach jeder dieser Nummern steht somit ein Paar $(W_i,B_j)$ auf dem Brett. Für jedes $i$ steht zweimal derselbe Partner $B_{f(i)}$ daneben. Andernfalls wäre die schwarze Ankündigung unmöglich.

Jedes $B_j$ muss an mindestens zwei der acht Plätze nach einem ungeraden schwarzen Zug erscheinen. Bei weniger als zwei früheren Vorkommen könnte Weiß nach dem hypothetischen schwarzen Springerzug weder sofort noch durch Ankündigung ein drittes Auftreten derselben Stellung erreichen. Ein angekündigter weißer Zug, der eine frühere Stellung wiederherstellt, darf weder eine Figur schlagen noch einen Bauern bewegen oder ein Rochaderecht verlieren. Selbst ein durch den Springerauszug frei gewordener Turmzug scheidet damit aus. Es bleibt ein Springerzug, der die schwarzen Springer unverändert lässt. Auch nach den weißen Zügen kommt $B_j$ nur dann vor, wenn es zuvor nach dem zugehörigen ungeraden schwarzen Zug auf dem Brett stand. Da es insgesamt nur acht Plätze gibt, kommt jedes $B_j$ genau zweimal vor. Damit ist $f$ eine Bijektion.

Betrachten wir die zwei Vorkommen eines festen $B_j$ und jeweils den nächsten weißen Zug. Für die drei weißen Springerstellungen $W_i$ mit $f(i)\ne j$ ist nach dem Paar $(W_i,B_j)$ keine sofortige Reklamation möglich. Eine Ankündigung muss zu zwei früheren identischen Stellungen mit Schwarz am Zug führen. Die einzigen zwei verfügbaren Plätze sind gerade die beiden betrachteten. Daher müssen beide zu derselben weißen Aufstellung $E_j$ führen. Sie muss von allen drei nicht zugeordneten $W_i$ erreichbar sein. Auch vom vierten $W_i$ ist sie erreichbar, da dieser Übergang in der gespielten Folge stattfand.

Die einzige gemeinsame Nachbarstellung aller vier weißen Springerstellungen ist $O$. Sind beide Springer ausgerückt, kann dies nur aus den höchstens zwei Stellungen geschehen, in denen bereits einer auf seinem Zielfeld stand. Bleibt genau ein Springer ausgerückt, bestimmt das fehlende Heimatfeld, welcher Springer bereits ausgerückt war. Die beiden Heimatfelder lassen sich nicht mit einem Springerzug verbinden. Auch hier kommen höchstens zwei Ausgangsstellungen infrage. Folglich kehrt Weiß nach jedem ungeraden Zug mit seinem nächsten Zug vollständig nach Hause zurück.

## Alle schwarzen Möglichkeiten

Man ordne die vier schwarzen Einzelstellungen $A,C,F,H$ mit Zielfeldern a6, c6, f6, h6 jeweils zweimal zu einem Wort der Länge acht an. In den sieben Lücken muss Schwarz von der vorherigen zur nächsten Einzelstellung über eine gemeinsame Zwischenstellung ziehen. Weiß ist beim ersten Zug des Übergangs zu Hause. Eine schwarze Heimkehr in einer Lücke würde neben dem Anfang und dem Ende ein drittes Vorkommen der Grundstellung erzeugen. Das widerspricht Bedingung 1.

Die Tabelle listet alle übrigen Nachbarn auf. In jeder Klammer stehen die beiden Felder der schwarzen Springer.

| Buchstabe | Mögliche Zwischenstellungen |
|---|---|
| A | (a6,f6), (a6,h6), (b4,g8), (c5,g8) |
| C | (c6,f6), (c6,h6), (a5,g8), (b4,g8), (d4,g8), (e5,g8) |
| F | (a6,f6), (c6,f6), (b8,d5), (b8,e4), (b8,g4), (b8,h5) |
| H | (a6,h6), (c6,h6), (b8,f5), (b8,g4) |

Für verschiedene aufeinanderfolgende Buchstaben gibt es genau einen gemeinsamen Eintrag. Gleiche Buchstaben erlauben 4, 6, 6 oder 4 Einträge. Jeder Eintrag bestimmt beide schwarzen Züge der Lücke eindeutig. Die schwarzen Springer bleiben auf den Reihen 4 bis 8, die weißen auf 1 oder 3. Sie treffen nicht aufeinander und kein Springer kann den gegnerischen König angreifen. Die übrigen Figuren geben kein Schach. Insbesondere bleiben die Läufer und Damen hinter ihren Bauern eingeschlossen. Jede tabellierte Folge ist daher legal.

Umgekehrt wählt man ein solches Wort und eine beliebige Bijektion $f$. Beim Buchstaben $j$ spielt Weiß zum zugehörigen $W_{f^{-1}(j)}$ und im nächsten Zug zurück. Schwarz beginnt mit dem ersten Buchstaben, spielt die gewählten Übergänge und kehrt nach dem letzten Buchstaben nach Hause zurück. Nun ist ausschließlich beim ersten weißen Auszug Schwarz noch in seiner Heimatstellung. Deshalb kann Weiß am Ende auch keinen Zug zum dritten Auftreten einer Stellung ankündigen. Jedes zugeordnete Paar mit Weiß am Zug kam genau zweimal vor. Ebenso trat jedes $(O,B_j)$ mit Schwarz am Zug zweimal auf. Schwarz kann somit immer den zugeordneten Springerzug ankündigen. Weiß kann nach allen 16 Springerzugpaaren die Rückkehr seines Springers ankündigen.

Jede Zwischenstellung gehört zu höchstens zwei Buchstaben, die zusammen höchstens vier Plätze belegen. Zwischen diesen Plätzen liegen höchstens drei direkt verbindende Lücken. Die Zwischenstellung kann also mit Weiß am Zug höchstens dreimal auftreten. Mit Schwarz am Zug kommt jeder einzelne weiße Auszug höchstens zweimal vor. Auch unter den geprüften Fortsetzungen kommt keine Stellung fünfmal vor. Eine dritte Begegnung mit derselben Stellung unterwegs schließt keine Folge aus. [Delayed.txt](Delayed.txt) zeigt ein Beispiel ohne dreimaliges Auftreten einer Stellung bis zur Rückkehr.

## Auszählung

Sei $I_j$ gleich eins, falls die beiden Vorkommen des Buchstabens $j$ nebeneinanderstehen, sonst null. Ein Wort hat genau

$$
\prod_j \bigl(1+(d_j-1)I_j\bigr),\qquad d=(4,6,6,4)
$$

schwarze Realisierungen. Beim Ausmultiplizieren bindet man für jede ausgewählte Teilmenge von $k$ Buchstaben ihre beiden Vorkommen zu jeweils einem Block zusammen. Das ergibt $(8-k)!/2^{4-k}$ Wörter. Weitere Nachbarschaften bleiben erlaubt. Die Koeffizienten von $(1+3t)^2(1+5t)^2$ sind $1,16,94,240,225$. Daraus folgen

$$
2520+10080+16920+14400+5400=49\,320
$$

schwarze Zugfolgen. Jede lässt genau $4!=24$ Zuordnungen der weißen Springerzüge zu. Wort, Zuordnung und Zwischenstellungen lassen sich aus der gespielten Folge eindeutig zurücklesen. Damit erhält man **1.183.680** verschiedene Zugfolgen.

[Enumerate.py](Enumerate.py) erzeugt die Nachbartabelle per python-chess, prüft die legalen Übergänge und zählt unabhängig von der Formel die 2.520 Wörter mit allen zulässigen Zwischenstellungen aus. [Enumerate.txt](Enumerate.txt) enthält das Protokoll. In **998.784** der Zugfolgen kommt bis zur Rückkehr keine Stellung öfter als zweimal vor. Auch hierbei geht es um tatsächliche Vorkommen. Für diese Zahl spielt es keine Rolle, ob ein ungespielter Zug eine Reklamation ermöglicht hätte.

## Verschärfung auf alle möglichen Ansprüche

Bei **107.712** der kürzesten Zugfolgen hätte zu keinem Zeitpunkt eine Seite Remis beanspruchen können, selbst wenn sie einen anderen legalen Zug angekündigt hätte. Das gilt genau dann, wenn die sieben schwarzen Zwischenstellungen in den Lücken paarweise verschieden sind.

Wiederholt sich eine Zwischenstellung, so folgt nach dem zweiten Mal wieder ein schwarzer Springerzug von dort zu einem Buchstaben und dann die weiße Heimkehr. Jetzt kann Schwarz durch Ankündigung der Umkehr seines letzten Zuges die dritte Begegnung mit der Zwischenstellung bei weißen Springern zu Hause herbeiführen. Das gilt auch beim achten Buchstaben.

Für die Gegenrichtung seien die Zwischenstellungen alle verschieden. Bis zur Rückkehr erscheint keine Stellung dreimal. Bei einer Ankündigung, die eine Wiederholung herbeiführen soll, bleiben wegen Figurenzahl, Bauern und Rochaderechten nur Springerzüge. In jedem Block aus vier Halbzügen gibt es vier mögliche Zeitpunkte.

* Vor dem weißen Auszug ist die schwarze Zwischenstellung neu. Nur die Heimatstellung kommt auch am Schluss vor. Dort gab es vorher erst einen weißen Auszug.
* Nach dem weißen Auszug stand das betreffende $W_i$ höchstens einmal davor mit Weiß am Zug auf dem Brett.
* Nach dem schwarzen Zug zum Buchstaben $B_j$ gab es höchstens einen früheren weißen Zug mit demselben $B_j$ auf dem Brett.
* Nach der weißen Rückkehr käme nur eine Stellung mit Weiß am Zug und allen weißen Springern zu Hause infrage. Jedes solche Brett wurde bisher höchstens einmal besucht.

Damit scheidet auch die Ankündigung eines dritten Auftretens aus. Die Auszählung ergibt 4.488 schwarze Wege mit ausschließlich unterschiedlichen Zwischenstellungen. Multipliziert mit 24 ergibt das die genannte Anzahl.

[CheckAll.py](CheckAll.py) spielt alle 1.183.680 Folgen in einem aus legalen Zügen aufgebauten Graphen nach. Zu jeder der 95 möglichen Stellungen werden sämtliche legalen Nachfolger berechnet. Für eine Wiederholung kommen nur Nachfolger infrage, die ebenfalls im Graphen liegen. Das Programm vergleicht jeden möglichen Zielzustand mit den bisher mindestens zweimal besuchten Stellungen. Es prüft außerdem alle verlangten Ansprüche nach der Rückkehr. [Protokoll der vollständigen Prüfung](CheckAll.txt)

| Bis einschließlich der Rückkehr | Zugfolgen |
|---|---:|
| Keine Reklamation möglich | 107.712 |
| Reklamation nur durch Ankündigung möglich | 891.072 |
| Mindestens eine Stellung tatsächlich dreimal erreicht | 184.896 |
| **Summe** | **1.183.680** |

Die Mindestlänge und die Einteilung beruhen auf dem obigen mathematischen Argument. Die Anzahlen sind durch Programme kontrolliert. Die Existenz des Beispiels mit der stärksten Eigenschaft und die Aussagen zum Spielwert wurden zusätzlich in Lean geprüft.
