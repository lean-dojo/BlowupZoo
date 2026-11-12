"""Mode tables and parameters of the packed radial evaluation on B(0, 32).

Reads the pinned root table bessel_zeros.mat (the binary64 roots that the Lean root tables embed),
refines every root to the nearest multiple of 2^-64 of the exact root of its boundary function
(mpmath at 80 digits from the stored root; the refined roots are certified in Lean by a sign
change at (N - 1)/2^64 and (N + 1)/2^64 inside the enclosure of the stored root), lists the modes
of each sector in the order of the eigenvector coordinates (even: meridional modes
of even degree, then azimuthal modes of odd degree; odd: meridional modes of odd degree, the first
being e_z at the root 0, then azimuthal modes of even degree), and chooses for every mode the
number K of series terms: the smallest K with alpha0^2 <= 2 (K + 1)(2(l - 1) + 2K + 3) and
tail_{m,K}(alpha0) <= 2^-T for m = l - 1, l, l + 1. It then evaluates the rounded coefficients
exactly as `radialCoeffInt` does, reports the largest coefficient and the slot width, and writes
the mode tables (rows: kind 0 meridional / 1 azimuthal, degree, refined root numerator at
2^-64, number of terms) as modes.json for `packed_int_rows%`, and the parameters as radial-parameters.json.

Usage: radial-modes.py SOURCE_BESSEL_ZEROS_MAT OUT_DIR
"""
import json, math, sys
from fractions import Fraction as F
import numpy as np, scipy.io
import mpmath

E = 64
T = 76
PC = 72
mpmath.mp.dps = 80

def dfact_odd(n):  # (2n+1)!!
    r = 1
    for k in range(n):
        r *= 2 * k + 3
    return r

def modes(Y, Z, sector):
    out = []
    if sector == 'even':
        blocks = [('meridional', 2 * m + 2) for m in range(48)] + [('azimuthal', 2 * m + 1) for m in range(48)]
    else:
        blocks = [('meridional', 2 * m + 1) for m in range(48)] + [('azimuthal', 2 * m + 2) for m in range(47)]
    for kind, l in blocks:
        tab = Y if kind == 'meridional' else Z
        if l > tab.shape[0]:
            continue
        row = [float(v) for v in tab[l - 1]]
        vals = [row[0]]
        for v in row[1:]:
            if v == 0:
                break
            vals.append(v)
        for c, v in enumerate(vals):
            if v == 0 and not (kind == 'meridional' and l == 1 and c == 0):
                continue
            out.append((kind, l, refine(kind, l, v)))
    return out


def g(l, x):
    """g_l(x) = j_l(x) / x^l."""
    return mpmath.sqrt(mpmath.pi / (2 * x)) * mpmath.besselj(l + mpmath.mpf(1) / 2, x) / x ** l


def boundary(kind, l, x):
    if kind == 'meridional':
        return ((l - 1) * (2 * l + 1) - x * x) * g(l, x) + (x * x - l * (l - 1) * (l + 2)) * g(l + 1, x)
    return l * g(l, x) - x * x * g(l + 1, x)


def refine(kind, l, v):
    """The numerator N of the multiple of 2^-E nearest to the root near the stored root v, with a
    sign change of the boundary function at (N - 1)/2^E and (N + 1)/2^E."""
    if v == 0:
        return 0
    r = mpmath.findroot(lambda x: boundary(kind, l, x), mpmath.mpf(v))
    assert abs(r - v) < 1e-11, (kind, l, v, r)
    N = int(mpmath.nint(r * 2 ** E))
    lo, hi = mpmath.mpf(N - 1) / 2 ** E, mpmath.mpf(N + 1) / 2 ** E
    assert boundary(kind, l, lo) * boundary(kind, l, hi) < 0, (kind, l, v)
    return N

def tail_ok(a, m, K):
    # a^(m+2K) 2^T <= 2^(E(m+2K)+K) K! (2m+2K+1)!!
    return a ** (m + 2 * K) * 2 ** T <= 2 ** (E * (m + 2 * K) + K) * math.factorial(K) * dfact_odd(m + K)

def choose_K(kind, l, a):
    if a == 0:
        return 0
    Q = 2 ** E
    K = 0
    while True:
        ok = a * a <= Q * Q * (2 * (K + 1) * (2 * (l - 1) + 2 * K + 3))
        ok = ok and tail_ok(a, l - 1, K) and tail_ok(a, l, K) and tail_ok(a, l + 1, K)
        if ok:
            return K
        K += 1

def signed_round(P, x, D):
    m = abs(x) * 2 ** P // D
    return -m if x < 0 else m

def ysn(l, a, m, t):
    base = a * a - l * (l - 1) * (l + 2) * 2 ** (2 * E)
    return (-base if t % 2 == 1 else base) * a ** (m + 2 * t)

def yden(l, m, t):
    return (2 * l + 1) * math.factorial(t) * dfact_odd(m + t) * 2 ** (2 * E + E * (m + 2 * t) + t)

def asn(l, a, t):
    base = a * a - (l + 2) * (l - 1) * 2 ** (2 * E)
    return (base if t % 2 == 1 else -base) * a ** (l + 2 * t - 1)

def aden(l, t):
    return math.factorial(t) * dfact_odd(l + t) * 2 ** (E * (l + 2 * t + 1) + t)

def zsn(a, l, t):
    v = a ** (l + 2 * t)
    return -v if t % 2 == 1 else v

def zden(l, t):
    return math.factorial(t) * dfact_odd(l + t) * 2 ** (E * (l + 2 * t) + t)

def idx(m, K, p):
    if m <= p and (p - m) % 2 == 0 and (p - m) // 2 < K:
        return (p - m) // 2
    return None

def coeff_int(md, c, p):
    kind, l, a, K = md
    if kind == 'azimuthal':
        if c != 0:
            return 0
        t = idx(l, K, p)
        return signed_round(PC, zsn(a, l, t), zden(l, t)) if t is not None else 0
    if a == 0:
        return 2 ** PC if p == 0 else 0
    def sr(m, d, neg):
        t = idx(m, K, p)
        if t is None:
            return 0
        x = ysn(l, a, m, t)
        return signed_round(PC, -x if neg else x, yden(l, m, t) * d)
    def ar(cc):
        return sum(signed_round(PC, cc * asn(l, a, t), aden(l, t)) for t in range(K))
    if c == 0:
        return (ar(l) if p == l - 1 else 0) + sr(l - 1, 1, False) + sr(l + 1, 1, False)
    return (ar(1) if p == l - 1 else 0) + sr(l - 1, l, False) + sr(l + 1, l + 1, True)

def main():
    src, outdir = sys.argv[1], sys.argv[2]
    Zt = scipy.io.loadmat(src)
    Y, Z = Zt['Y_zeros'], Zt['Z_zeros']
    report = {}
    tables = {}
    for sector in ['even', 'odd']:
        ms = [(k, l, a, choose_K(k, l, a)) for (k, l, a) in modes(Y, Z, sector)]
        N = max(l + 1 + 2 * K for (_, l, _, K) in ms) + 1
        Kmax = max(K for (*_, K) in ms)
        # largest rounded coefficient, sampled exactly over all modes and powers
        gmax = 0
        for md in ms:
            kind, l, a, K = md
            ps = range(0, N)
            for c in (0, 1):
                for p in ps:
                    v = coeff_int(md, c, p)
                    if v:
                        gmax = max(gmax, abs(v).bit_length())
        report[sector] = dict(modes=len(ms), N=N, Kmax=Kmax, G=gmax,
                              parity=sorted({((l - 1) if k == 'meridional' else l) % 2 for (k, l, a, K) in ms if a}))
        tables[sector] = ([0 if k == 'meridional' else 1 for (k, *_) in ms] +
                          [l for (_, l, _, _) in ms] + [a for (_, _, a, _) in ms] +
                          [K for (*_, K) in ms])
        print(sector, report[sector], flush=True)
    with open(f"{outdir}/radial-parameters.json", 'w') as f:
        json.dump(dict(E=E, T=T, PC=PC, sectors=report), f, indent=1)
        f.write("\n")
    with open(f"{outdir}/modes.json", 'w') as f:
        json.dump({k: [str(v) for v in vals] for k, vals in tables.items()}, f)
        f.write("\n")

if __name__ == '__main__':
    main()
