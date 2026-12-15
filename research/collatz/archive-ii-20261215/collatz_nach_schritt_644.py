"""Welche Zahlen erreicht die betrachtete Progression nach Schritt 644?

Die Startwerte sind N(t)=N0+S*t, t>=0. Aus der expliziten Konstruktion
unten ergibt sich C^644(N(t))=B+3^500*t. Die Funktion verify_prefix
prüft dies affin für sämtliche t und prüft zugleich den ersten Abstieg.
B ist der kleinste positive Vertreter seiner Klasse.

Für 3 ∤ x sucht padding_exponent das kleinste e>=0 mit 2^e*x=B mod 3^500.
Die Ordnung von 2 modulo 3^k ist 2*3^(k-1): 4-1 hat genau einen
Dreierfaktor, und Kubieren erhöht v_3(u-1) für u=1 mod 3 genau um 1
(denn u^2+u+1 = 3 mod 9). Daher erzeugt 2 alle Einheiten und jede
Exponentklasse hat beim Übergang von k zu k+1 genau drei mögliche Lifts.
Es folgt t=(2^e*x-B)/3^500 >=0. Nach 644+e gewöhnlichen Schritten
erreicht N(t) exakt x. Es genügt, e in modularer Arithmetik zu bestimmen;
die Zahl 2^e selbst kann für übliche Rechner zu groß sein.

Für x=1 geben alle e=e0+j*2*3^499 eine unendliche explizite Teilfolge
mit genau 644+e Schritten bis zur ersten 1. Vor dem ersten Abstieg sind
alle Werte >=N(t)>1; danach wird die Zweierpotenz direkt halbiert.
Das ist eine Spezialrechnung zum Satz von Kenneth G. Monks über die
Suffizienz arithmetischer Progressionen, kein Beweis der allgemeinen Vermutung.
"""
import sys

MODULUS = 3**500
PERIOD = 2*3**499


def step(x):
    return 3*x+1 if x % 2 else x//2


def family():
    modulus2 = 2**383
    v = (2**240 - 138*3**240)*pow(19683*3**491, -1, modulus2) % modulus2
    return 27+4096*3**251*v, 2**395*3**251


def verify_prefix():
    first, stride = family()
    value, slope = first, stride
    for _ in range(644):
        assert slope % 2 == 0 and value >= first and slope >= stride
        if value % 2:
            value, slope = 3*value+1, 3*slope
        else:
            value, slope = value//2, slope//2
    assert 0 < value < min(first, MODULUS) and value % 3 == 1
    assert slope == MODULUS < stride
    return value


def padding_exponent(x, target):
    if x < 1 or x % 3 == 0:
        raise ValueError('x muss positiv und teilerfremd zu 3 sein.')
    e = 0 if x % 3 == target % 3 else 1
    period, modulus = 2, 3
    for _ in range(2, 501):
        modulus *= 3
        candidates = [s for s in (e, e+period, e+2*period)
                      if pow(2,s,modulus)*x % modulus == target % modulus]
        assert len(candidates) == 1
        e = candidates[0]
        period *= 3
    assert 0 <= e < PERIOD and pow(2,e,MODULUS)*x % MODULUS == target
    return e


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Ohne -O starten.')
    b = verify_prefix()
    y = b
    for _ in range(5386):
        assert y != 1
        y = step(y)
    assert y == 1
    assert padding_exponent(b,b) == 0
    assert padding_exponent(2*b,b) == PERIOD-1
    x = int(sys.argv[1]) if len(sys.argv)>1 else 1
    print('Erste Treffzeit der 1 ab dem kleinsten Start: 6030')
    print('B =', b)
    print('x =', x, 'e =', padding_exponent(x,b))
