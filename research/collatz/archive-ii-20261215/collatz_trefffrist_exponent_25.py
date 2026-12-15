"""Exaktes Zertifikat für den kleinsten Exponenten q mit der Eigenschaft:
Alle n=27+2^59*3^q*t (t>=0) haben beidseitige Trefffrist 95.

Die Frist ist das Minimum von max(i,j) über positive m<n mit C^i(n)=C^j(m).
C halbiert gerade Zahlen und schickt ungerade auf 3x+1. Das Programm benötigt
Python 3 und prüft mathematische Ungleichungen für ganze Parameterfamilien.

Begründung der unteren Schranke: Jeder Rückwärtspfad verwendet Verdopplungen
und Schritte (z-1)/3, letztere nur von einer geraden Zahl zu einer ungeraden.
Bei ungeradem Start erfordert damit jede Division eine eigene vorherige
Verdopplung. Das Paar hat Wirkung (2z-1)/3. Bei geradem Start kann die erste
Division unmittelbar erfolgen. Lässt man für eine vorgegebene Anzahl von
Divisionen alle nicht erforderlichen Verdopplungen weg, wird der Endwert
höchstens kleiner (alle Operationen sind monoton). In der Koordinate z+1
multipliziert jedes Paar mit 2/3. Die erste unmittelbare Division liefert
(z+2)/3 als neue Koordinate. Mehr Paare senken beide unteren Schranken.
Für h verbleibende Schritte sind daher (bei d>0) sämtliche Vorfahren
mindestens 2^(d-e)*(z+1+e)/3^d - 1, e=1 bei geradem z, d=floor((h+e)/2).
Auch der Pfad ohne Division erfüllt diese Schranke. Wenn d=0, sind nur
Verdopplungen oder der leere Pfad möglich.

Der Prüfer vergleicht konstanten Term und Steigung dieser Schranke mit
27+N*t. Wo die Schranke noch nicht ausreicht, verzweigt er nach beiden
erlaubten Rückschritten. Der Koeffizient bleibt gerade, damit ist die
Parität unabhängig von t. Ergibt sich bei unbekanntem Rest modulo 3 ein
ungeprüfter Zweig, liefert der Prüfer False. True zertifiziert also alle
t>=0. Die oberen Fristen und der Gegenzeuge für q=24 werden separat geprüft.
"""


def step(x):
    return 3*x + 1 if x % 2 else x//2


def certify(q):
    stride = 2**59 * 3**q

    def safe(offset, slope, remaining):
        # Aktueller Wert z=offset+slope*t.
        assert slope % 2 == 0
        if offset < 27 or slope < stride:
            return False
        even = int(offset % 2 == 0)
        divisions = (remaining + even)//2
        if divisions == 0:
            return True
        numerator = 2**(divisions - even)
        denominator = 3**divisions
        if (numerator*(offset + 1 + even) >= 28*denominator
                and numerator*slope >= stride*denominator):
            return True
        if slope % 3 == 0 and offset % 3 == 0:
            return True  # Alle Vorfahren sind wiederholte Verdopplungen.
        if not safe(2*offset, 2*slope, remaining-1):
            return False
        if not even:
            return True
        if slope % 3:
            return False
        if offset % 3 != 1:
            return True
        return safe((offset-1)//3, slope//3, remaining-1)

    offset, slope = 27, stride
    for _ in range(95):
        if not safe(offset, slope, 94):
            return False
        if offset % 2:
            offset, slope = 3*offset+1, 3*slope
        else:
            offset, slope = offset//2, slope//2
    # C^95(n)=3m+1 mit kleinerem ungeradem m=15+2*3^(36+q)*t.
    assert (offset, slope) == (46, 2*3**(37+q))
    assert slope//3 < stride
    return True


def witness():
    n = 27 + 2**59 * 3**24 * 49274
    m = 7702687159099733639465880159821823
    assert 0 < m < n
    x = m
    for _ in range(94):
        x = step(x)
    assert x == step(n)
    return n, m


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Bitte ohne -O starten.')
    assert certify(25)
    print('q=25 verifiziert. Gegenzeuge (n,m) für q=24:', witness())
