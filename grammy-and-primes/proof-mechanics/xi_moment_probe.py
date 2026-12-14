"""Numerical (not interval-certified) evaluation of actual xi moments.
Run with Python 3 and mpmath. No zeta-zero table is used.
"""
import json
import math
import mpmath as mp


def probe(dps):
    with mp.workdps(dps):
        def log_h(w):
            s = mp.mpf('0.5') + mp.sqrt(1 - w)
            return (mp.log(s * (s - 1) / 2) - s / 2 * mp.log(mp.pi)
                    + mp.loggamma(s / 2) + mp.log(mp.zeta(s)))
        coeff = mp.taylor(log_h, 0, 9)
        raw = [-(j + 1) * coeff[j + 1] for j in range(9)]
        moments = [v / raw[0] for v in raw]
        determinants = []
        for n in range(1, 5):
            mats = [mp.matrix([[moments[i+j] for j in range(n)] for i in range(n)]),
                    mp.matrix([[moments[i+j+1] for j in range(n)] for i in range(n)]),
                    mp.matrix([[moments[i+j]-moments[i+j+1] for j in range(n)] for i in range(n)])]
            determinants.append([mp.det(mat) for mat in mats])
        assert all(v > 0 for row in determinants for v in row)
        return {'raw': [mp.nstr(v, 22) for v in raw],
                'normalized': [mp.nstr(v, 22) for v in moments],
                'leading_determinants': [[mp.nstr(v, 15) for v in row] for row in determinants]}


def prime_sanity(n=1_000_000):
    # -zeta'/zeta(3/2) = sum Lambda(k)/k^(3/2).
    # The exact omitted positive tail is <= 2(log(n)+2)/sqrt(n).
    sieve = bytearray(b'\x01') * (n + 1)
    sieve[:2] = b'\x00\x00'
    for p in range(2, math.isqrt(n) + 1):
        if sieve[p]:
            sieve[p*p:n+1:p] = b'\x00' * ((n-p*p)//p+1)
    terms = []
    for p in range(2, n + 1):
        if sieve[p]:
            k = p
            while k <= n:
                terms.append(math.log(p) / k**1.5)
                k *= p
    partial = math.fsum(terms)
    tail_bound = 2 * (math.log(n) + 2) / math.sqrt(n)
    with mp.workdps(60):
        s = mp.mpf('1.5')
        arch = 1/s + 1/(s-1) - mp.log(mp.pi)/2 + mp.digamma(s/2)/2
        expected = (arch + mp.diff(mp.zeta,s)/mp.zeta(s))/2
        # Floating-point evaluation of the analytic enclosure, not a rigorous
        # numerical certificate; the exact tail formula is independent.
        low, high = (arch - partial - tail_bound)/2, (arch-partial)/2
        assert low < expected < high
        return {'cutoff':n,'prime_power_terms':len(terms),
                'partial':format(partial,'.15g'),'tail_upper':format(tail_bound,'.15g'),
                'raw_m0_lower':mp.nstr(low,15),'raw_m0_upper':mp.nstr(high,15),
                'raw_m0_direct':mp.nstr(expected,22)}


if __name__ == '__main__':
    a, b = probe(70), probe(100)
    assert a == b, 'printed values not stable across precisions'
    print(json.dumps({'scope':'numerical actual xi moments; not a rigorous positivity certificate',
                      'mpmath_version':mp.__version__, 'precisions':[70,100],
                      'column_order':['Gram','lower','upper'],**b,
                      'prime_side_sanity':prime_sanity()},indent=2))
