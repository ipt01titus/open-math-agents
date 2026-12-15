# Was ein einzelnes Collatz-Gegenbeispiel in den Parameterklassen erzwingen würde

C ist die gewöhnliche Collatz-Abbildung. Nach dem festen Präfix von 644 Schritten haben die untersuchten Starts den Wert X(t)=B+3^500 t mit 0<B<3^500 und B≡1 modulo 3. Im Folgenden heißt eine Zahl gut, wenn ihre Bahn die 1 erreicht, andernfalls schlecht. Diese Einteilung gilt auch für eine Bahn, die in einen weiteren Zyklus geraten würde.

**Satz.** Fixiere d≥0 und 0≤r<2^d. Unter den t≤U mit t≡r modulo 2^d gibt es für alle hinreichend großen U mindestens c·U^0,84 gute X(t), mit festem c>0. Existiert irgendwo ein schlechtes positives Startglied, so gilt auch für die Zahl der schlechten X(t) in derselben Klasse eine untere Schranke c'·U^0,84 mit c'>0. Konstanten und Beginn der Gültigkeit dürfen von der fixierten Klasse abhängen. Die Aussage macht keine Behauptung über eine positive Dichte.

## Ausgangssatz

Krasikov und Lagarias, *Bounds for the 3x+1 Problem using Difference Inequalities*, Acta Arithmetica 109 (2003), Satz 6.1: Für jede feste positive Zahl a mit 3∤a erreichen für alle hinreichend großen V mindestens V^0,84 der Zahlen n≤V unter der verkürzten Abbildung T den Wert a. T halbiert einen geraden Wert und ersetzt einen ungeraden durch (3n+1)/2. Jeder verkürzte Schritt besteht aus einem oder zwei gewöhnlichen Schritten. [Originalarbeit](https://arxiv.org/abs/math/0205002)

Wähle a=1 für die guten Zahlen. Gibt es ein Gegenbeispiel, so enthält seine Bahn ein schlechtes a mit 3∤a: Entferne zunächst sämtliche Zweierfaktoren und führe einen ungeraden Schritt aus. Alle gezählten Vorfahren von a haben denselben Status wie a.

## Übertragung der Anzahl

1. **Durch drei teilbare Vorfahren.** Aus jedem gezählten n erzeuge eine Zahl g≤5n mit 3∤g und demselben Status. Für 3∤n setze g=n. Andernfalls schreibe n=2^v m mit ungeradem m und setze g=2^v(4m+1). Dann ist 3∤g und 3(4m+1)+1=4(3m+1). Nach Entfernung der Zweierfaktoren treffen die Bahnen deshalb zusammen. Die Abbildung hat höchstens zwei Urbilder pro g: Auf dem geänderten Zweig liest man v als Zweierbewertung von g ab und gewinnt m eindeutig zurück. Das vermeidet einen mit V wachsenden Zählverlust.

2. **Der fixierte Parameterrest.** Für t=r+2^d u (u≥0) haben alle X(t) dieselben ersten d verkürzten Paritätsentscheidungen. Die Differenz gegenüber dem Start X(r) ist zunächst 2^d·3^500 u. Nach jedem Schritt verliert sie einen Zweierfaktor, und bei einem ungeraden Schritt kommt ein Dreierfaktor hinzu. Nach d Schritten bilden die Endpunkte genau die Progression D+Qu mit D=T^d(X(r)) und Q=3^(500+p), wobei p die Anzahl ungerader Schritte im Präfix ist. Es gilt 3∤D, denn T erhält die Teilerfremdheit zu 3.

3. **Treffen dieser Endpunkte.** Setze F=2·3^(499+p). Die Zahl 2 hat modulo Q die Ordnung F und erzeugt alle Einheiten. Das folgt aus v₃(4−1)=1 und v₃(z³−1)=v₃(z−1)+1 für z≡1 modulo 3. Daher gibt es zu g genau ein e zwischen 0 und F−1 mit w=2^e g≡D modulo Q. Sein Status ist derselbe wie der von g, da w nach e Halbierungen g erreicht. Für festes w gibt es höchstens F Möglichkeiten für (g,e). Nur endlich viele n können w<D liefern, denn w≥g≥n. Alle übrigen w haben die Form D+Qu und bestimmen somit genau einen gültigen Parameter t.

4. **Größenvergleich.** Für n≤V gilt w≤5·2^(F−1) V und damit t≤r+K V mit K=5·2^(d+F−1)/Q. Jeder Parameter wird höchstens 2F-mal gezählt. Nach Abzug der endlich vielen kleinen Ausnahmen erhält man mindestens (V^0,84−O(1))/(2F) verschiedene Parameter. Einsetzen von V=⌊(U−r)/K⌋ liefert die Behauptung. Der riesige, aber von U unabhängige Faktor K macht diese Abschätzung für kleine Suchbereiche unergiebig.

## Folgerungen für den Beweisversuch

* Es genügte, in **einer** festen dyadischen Klasse für eine Folge U→∞ alle bis auf o(U^0,84) der dortigen Parameter t≤U als gut nachzuweisen. Das widerspräche der unter jedem Gegenbeispiel geltenden Untergrenze.
* Die geprüfte Rückkehr in 1337 Schritten gilt auf einer ganzen Klasse modulo 2^837. Auch dort gäbe es unter der Gegenbeispielannahme mindestens c'·U^0,84 schlechte Starts. Beim Treffen eines kleineren Familienparameters hätte dieser ebenfalls eine schlechte Bahn. Die quantitativ häufige Rückkehr und die Konvergenz zählen somit unterschiedliche Ereignisse.
* Die Übertragung ist eine Folgerung aus dem publizierten Vorfahrensatz. Eine obere Schranke für die Zahl der tatsächlich schlechten Parameter im benötigten Maßstab ist offen. Der allgemeine Beweis ist dadurch nicht erbracht.
