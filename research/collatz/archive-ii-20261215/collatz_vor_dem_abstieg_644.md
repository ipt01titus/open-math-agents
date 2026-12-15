# Treffen vor dem Abstieg im Schritt 644

Es gilt die gewöhnliche Collatz-Regel C; T fasst einen ungeraden Schritt mit der erzwungenen Halbierung zusammen. H(n) ist das Minimum von max(i,j) über Treffen C^i(n)=C^j(m) mit 1≤m<n. Untersucht wird die Progression aus dem Beweis „Beliebig lange, nachweislich endliche Trefffristen in der Restklasse 27 modulo 4096“: n=27+4096u, u=3^251 v, wobei 3^240(138+19683u)≡2^240 modulo 2^383. Nach 21 gewöhnlichen Schritten steht die Bahn bei Y=137+19683u, nach 240 ungeraden verkürzten Schritten bei Z=(3/2)^240(Y+1)−1. Z ist durch 2^143 teilbar und Z≡−1 modulo 3^240. Der strikte Abstieg erfolgt im Schritt 644.

**Ergebnisse.** Für die gesamte Progression gilt 505≤H(n)≤644. Jede kleinere Bahn, die überhaupt vor Schritt 644 eintrifft, hat bis zur Ankunft mindestens 71 ungerade Schritte gemacht. Dürfen kleinere Besucher höchstens 180 gewöhnliche Schritte machen, ist 644 der genaue erste Zeitpunkt auf der Ausgangsbahn.

## Die ersten drei Halbierungen nach dem Gipfel

Für mögliche Begegnungen mit beiden Uhren ≤504 enthält der Besucher höchstens 252 ungerade Schritte. Ein gemeinsamer gewöhnlicher Zwischenwert, der kein verkürzter Endpunkt ist, kann durch eine zusätzliche gerade Halbierung synchronisiert werden. Das verbraucht keinen zusätzlichen ungeraden Schritt. Bis zum Zielschritt 500 bleibt man bei diesem Übergang im Anstieg. Der Präfix- und Anstiegsausschluss aus dem vorigen Beweis gilt dort auch mit Budget 252: Am Start n sind sämtliche Vorfahren Verdopplungen, weil n durch 3 teilbar ist. Ab dem ersten verkürzten Schritt enthält die Differenz zur Referenzbahn von 27 den Faktor 3^252 (statt nur 3^251). Beim langen Anstieg enthält die Differenz nach dem dortigen Schnitt sogar 3^260. Der Gipfel Z selbst ist ebenfalls ein verkürzter Endpunkt und kann wegen Z≡2 modulo 3 kein Zwischenwert unmittelbar nach einem gewöhnlichen ungeraden Schritt sein.

Beim nächsten Ziel Z/2 in Schritt 502 kommt ein neuer Zweig hinzu. Sein ungerader Vorgänger ist B=(Z−2)/6. B ist größer als n und hat nur den Vorgänger W=2B=(Z+1)/3−1. W ist ein verkürzter Endpunkt (W≡2 modulo 3); es ist der Gipfel eines Anstiegs von 239 ungeraden verkürzten Schritten aus Y'=(Y−1)/2=68+19683u/2, wobei u gerade ist.

Kein Besucher mit dem genannten Budget erreicht W. Dazu verfolge seinen verkürzten Weg rückwärts. Mit weniger als 239 Schritten bleibt sein Start mindestens Y'>n (in der Koordinate x+1 beträgt jeder Rückwärtsfaktor mindestens 2/3). Nach genau 239 Rückschritten mit d Verdopplungen ist der Wert 3^d(Y'+1)−1−E, wobei E bei 0 beginnt und unter Verdopplungen in 2E+1, sonst in 2E/3 übergeht. Folglich 0≤E≤2^d−1 und E>0 bei d>0. Abzüglich 3^d·19683u/2 ergibt sich ein positiver ganzzahliger Referenzwert z zwischen 69·3^d−2^d und 69·3^d−1. Die Differenz ist durch 3^260 teilbar; jeder verbleibende Rückschritt des Besuchers bleibt beim Referenzwert zulässig. Der weitere Rückweg hat die Form R(x)=a x−b, a>0, b≥0. Ist R(z)≥29, so ist a≥29/z und a·3^d·19683/2>4096. Der Besucher startet oberhalb von n. Andernfalls muss eine der positiven Referenzbahnen von 1 bis 28 den Wert z erreichen.

Für d=0 ist z=68. Für d=1 ist z=205, denn E ist ganzzahlig und positiv. Für d=2,3 reichen die Intervalle [617,620] und [1855,1862]. Keiner dieser Werte liegt auf einer Referenzbahn. Ab d=4 ist die Untergrenze mindestens 5573, das Maximum der Referenzbahnen beträgt 4616. Damit ist der neue Zweig ausgeschlossen.

Z/4 (Schritt 503) ist 2 modulo 3 und hat nur Z/2 als Vorgänger. Bei Z/8 (Schritt 504) ist der alternative ungerade Vorgänger (Z/8−1)/3 durch 3 teilbar, weil Z≡8 modulo 9. Er ist größer als n und alle seine Vorfahren sind Verdopplungen. Auch die Zielwerte selbst sind in diesen Schritten größer als n. Daraus folgt H(n)≥505.

## Unbeschränkte Besucherdauer mit beschränkter Zahl ungerader Schritte

Der begleitende Prüfer verfolgt alle zulässigen gewöhnlichen Rückwege von den Zielschritten 501 bis 643 bis zur Tiefe 180. Er speichert einen Zustand als affine Funktion des beliebigen nichtnegativen Progressionsparameters. Er schneidet einen Zweig ab, sobald jede verbleibende Möglichkeit mindestens n ist. Für frühere Ziele genügt der bestehende Ausschluss mit Besucheruhr 500. In Schritt 644 erreicht der Besucher m=C^644(n)<n das Ziel mit Uhr null.

Angenommen, eine kleinere Bahn erreicht ein Ziel vor Schritt 644. Starte dieselbe Vergleichsbahn beim letzten Wert m'<n vor der Ankunft. Alle rückwärts durchlaufenen Eingänge auf diesem Teilstück sind mindestens n. Jede der a ungeraden Rückwärtsdivisionen (x−1)/3 trägt daher mindestens den Faktor (1−1/n)/3 bei; jede der e Verdopplungen hat Faktor 2. Da der Endwert rückwärts kleiner als n ist und der Anfangswert mindestens n, folgt

2^e < (3n/(n−1))^a.

Für n≥32768 und a≤70 ist die rechte Seite kleiner als 2^111. Dann wäre e≤110 und die kürzere Besucherdauer e+a≤180, was der Prüfer ausschließt. Das gilt auch für Besucher, die ursprünglich beliebig lange unterwegs sein durften.

Die Aussagen behandeln diese Progression. Für H(n) ohne Beschränkung der Besucheruhr bleibt das Intervall [505,644]; der allgemeine Collatz-Beweis bleibt offen.
