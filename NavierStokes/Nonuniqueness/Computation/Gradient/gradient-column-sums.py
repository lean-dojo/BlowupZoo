#!/usr/bin/env python3
"""Exact column sums of the gradient tables of the frozen (refined) candidate.

The gradient tables of the candidate with 1200 radial and 150 angular modes have, at the radial
frequency 2i of every output column t, the coefficient F_e(t, i) / scale_e with integers F_e
computed from the suffix sums of the grid numerators (2^136 times the words of
RefinedProfile/Data/u1.hex and u3.hex); the definitions are those of the Lean module
Profile.GradientConversion (gradientCell00, ..., gradientCell12). This script writes the sums
S_e(t, a) = sum_{i < 1203} |F_e(t, i)| i^a, a = 0, 1, 2, as decimal strings to
Profile/Data/GradientColumnSums.json: key "radial", index 15 j + 3 e + a for the columns
t = 2j, j <= 150, and the entries e = (0,0), (1,0), (0,1), (1,1), (2,2); key "swirl", index
9 l + 3 e + a for t = 2l + 1, l < 150, and e = (2,0), (0,2), (1,2). The kernel recomputes every
sum. It also prints the 54 moments sum_t t^b 2^a S_e(t, a) / scale_e (the entry (2,1) from (0,2)
with the power b + 1) and their upper bounds at six significant digits.

Usage: gradient-column-sums.py [--write] [--tables] [--lean-bounds]
  default   recompute the sums and compare them with the JSON file
  --write   write the JSON file
  --lean-bounds  print the six-digit upper bounds as the cases of gradientMomentBound
  --tables  also build the exact gradient tables with the operations of CompactifiedTrig.gradient
            (products with cos and sin, derivatives, quotients by sin) and check every
            coefficient against the column formulas and the moments against the tables
"""
import json
import os
import sys
from fractions import Fraction
from math import comb, lcm

HERE = os.path.dirname(os.path.abspath(__file__))
WORDS = os.path.join(HERE, "..", "RefinedProfile", "Data")
OUT = os.path.join(HERE, "..", "..", "Profile", "Data", "GradientColumnSums.json")
M, L, PRECISION = 1200, 150, 136
CELLS = M + 3
RADIAL = ["00", "10", "01", "11", "22"]
SWIRL = ["20", "02", "12"]
ORDERS = [(0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (0, 2)]


def words(name):
    text = "".join(open(os.path.join(WORDS, name + ".hex")).read().split())
    return [int(text[16 * i:16 * i + 16], 16) for i in range(len(text) // 16)]


def numerator(word):
    """The word times 2^136, exactly (every refined word is a multiple of 2^-136)."""
    sign, exponent, fraction = word >> 63, (word >> 52) & 2047, word & ((1 << 52) - 1)
    if exponent == 2047:
        raise ValueError("infinite or NaN word")
    mantissa, shift = (fraction, -1074) if exponent == 0 else (fraction + (1 << 52), exponent - 1075)
    shift += PRECISION
    if shift < 0 and mantissa % (1 << -shift):
        raise ValueError("word not on the grid")
    value = mantissa << shift if shift >= 0 else mantissa >> -shift
    if abs(value) > 1 << 140:
        raise ValueError("word above 16")
    return -value if sign else value


def conversion_numerator(l, j):
    n = l + 1
    if j > n:
        return 0
    return (1 if j == 0 else 2) * comb(2 * (n + j), n + j) * comb(2 * (n - j), n - j) * \
        (1 << (4 * L - 4 * n))


def suffix_columns(table):
    columns = []
    for l in range(L):
        s = [0] * (M + 10)
        for m in range(M - 1, -1, -1):
            s[m] = table[m][l] + s[m + 1]
        columns.append(s)
    return columns


def sub(n, k):
    return n - k if n >= k else 0


def diff_form(s, i):
    return (-(i + 1) * s(i + 2) - 2 * i * s(i + 1) + 2 * s(i) + 2 * i * s(sub(i, 1))
            + (i - 1) * s(sub(i, 2)))


def quot_form(s, i):
    return s(0) + s(1) if i == 0 else s(i - 1) + 2 * s(i) + s(i + 1)


def stencil(s):
    return lambda k: 4 * s(k) + k * (s(sub(k, 1)) - s(k + 1))


def setup():
    u1, u3 = words("u1"), words("u3")
    radial = [[numerator(u1[L * m + l]) for l in range(L)] for m in range(M)]
    swirl = [[numerator(u3[L * m + l]) for l in range(L)] for m in range(M)]
    cn = [[conversion_numerator(l, j) for j in range(L + 1)] for l in range(L)]
    divisor = [2 * (2 * l + 2) * (2 * l + 3) for l in range(L)]
    scale = 1
    for d in divisor:
        scale = lcm(scale, d)
    polar = [[(scale // divisor[l]) * cn[l][j] for j in range(L + 1)] for l in range(L)]
    weight = lambda u, j: (1 if 1 <= u <= j else 0) + (1 if u < j else 0)
    polar_suffix = [[sum(weight(u, j) * 2 * j * polar[l][j] for j in range(L + 1))
                     for u in range(L + 1)] for l in range(L)]
    return radial, swirl, cn, polar, polar_suffix, scale


def column_sums():
    radial, swirl, cn, polar, polar_suffix, scale = setup()
    sa, ss = suffix_columns(radial), suffix_columns(swirl)
    sums = {}
    for j in range(L + 1):
        def combine(coef):
            col = [sum(coef[l][j] * sa[l][n] for l in range(L)) for n in range(M + 10)]
            return lambda n: col[n]
        xi, eta, zeta = combine(cn), combine(polar), combine(polar_suffix)
        sig, sigz = stencil(eta), stencil(zeta)
        for i in range(CELLS):
            q_xi, q_sig, q_sigz = quot_form(xi, i), quot_form(sig, i), quot_form(sigz, i)
            values = [diff_form(xi, i), 2 * j * diff_form(sig, i),
                      2 * j * (scale * q_xi - q_sig), scale * q_xi - 4 * j * j * q_sig,
                      scale * q_xi - q_sigz]
            for e, v in enumerate(values):
                for a in range(3):
                    key = ("radial", j, e, a)
                    sums[key] = sums.get(key, 0) + abs(v) * i ** a
    for l in range(L):
        chi = lambda n: ss[l][n]
        om_col = [sum(((1 if l <= l2 else 0) + (1 if l < l2 else 0)) * ss[l2][n]
                      for l2 in range(L)) for n in range(M + 10)]
        om = lambda n: om_col[n]
        for i in range(CELLS):
            values = [diff_form(chi, i), quot_form(chi, i), quot_form(om, i)]
            for e, v in enumerate(values):
                for a in range(3):
                    key = ("swirl", l, e, a)
                    sums[key] = sums.get(key, 0) + abs(v) * i ** a
    return sums, scale


def moments(sums, scale):
    p736 = 1 << (4 * L + PRECISION)
    p136 = 1 << PRECISION
    denominators = {"00": 88 * p736, "10": 88 * scale * p736, "01": 44 * scale * p736,
                    "11": 44 * scale * p736, "22": 44 * scale * p736, "20": 88 * p136,
                    "02": 44 * p136, "12": 44 * p136}
    out = {}
    for e, name in enumerate(RADIAL):
        for a, b in ORDERS:
            total = sum((2 * j) ** b * 2 ** a * sums[("radial", j, e, a)] for j in range(L + 1))
            out[name, a, b] = Fraction(total, denominators[name])
    for e, name in enumerate(SWIRL):
        for a, b in ORDERS:
            total = sum((2 * l + 1) ** b * 2 ** a * sums[("swirl", l, e, a)] for l in range(L))
            out[name, a, b] = Fraction(total, denominators[name])
    for a, b in ORDERS:
        total = sum((2 * l + 1) ** (b + 1) * 2 ** a * sums[("swirl", l, 1, a)] for l in range(L))
        out["21", a, b] = Fraction(total, denominators["02"])
    return out


def upper_six(x):
    """The smallest decimal with six significant digits that is at least x > 0."""
    digits = len(str(int(x))) if x >= 1 else 0
    if x < 1:
        k = 0
        while x * 10 ** (k + 1) < 1:
            k += 1
        places = 6 + k
    else:
        places = 6 - digits
    unit = Fraction(1, 10 ** places) if places >= 0 else Fraction(10 ** -places)
    q = -(-x // unit) * unit
    return q


def exact_tables_check(sums_moments):
    """Rebuild the gradient tables with the operations of CompactifiedTrig.gradient."""
    radial, swirl, cn, polar, polar_suffix, scale = setup()
    sc = 1 << 8
    d = (1 << (4 * L + PRECISION)) * scale
    rr = [[scale * sum(radial[m][l] * cn[l][j] for l in range(L)) for j in range(L + 1)]
          for m in range(M)]
    def st(l, n):
        v = 3 * radial[n][l] if n < M else 0
        if n >= 1:
            v += n * radial[n - 1][l]
        if n + 1 < M:
            v -= (n + 1) * radial[n + 1][l]
        return v
    pp = [[-sum(st(l, m) * (scale // (2 * (2 * l + 2) * (2 * l + 3))) * 2 * j * cn[l][j]
                for l in range(L)) for j in range(L + 1)] for m in range(M + 1)]
    sw = [[swirl[m][l] * (scale << (4 * L)) for l in range(L)] for m in range(M)]

    class T:
        def __init__(s, mb, mt, c=None):
            s.mb, s.mt, s.c = mb, mt, (c if c is not None else {})

        def add(s, key, v):
            if v:
                nv = s.c.get(key, 0) + v
                if nv:
                    s.c[key] = nv
                else:
                    del s.c[key]

    u0, u1, u2 = T(2 * M + 1, 2 * L), T(2 * M + 1, 2 * L), T(2 * M + 1, 2 * L)
    for m in range(M):
        for j in range(L + 1):
            u0.add((1, 0, 2 * m + 1, 2 * j), rr[m][j] * sc)
    for m in range(M + 1):
        for j in range(L + 1):
            u1.add((1, 1, 2 * m + 1, 2 * j), pp[m][j] * sc)
    for m in range(M):
        for l in range(L):
            u2.add((1, 1, 2 * m + 1, 2 * l + 1), sw[m][l] * sc)

    def sum_sign(i, ip):
        return -1 if (i == 1 and ip == 1) else 1

    def diff_sign(i, ip, k, kp):
        if i == 0 and ip == 1:
            return 1 if k <= kp else -1
        if i == 1 and ip == 0:
            return 1 if kp <= k else -1
        return 1

    def mul(p, q):
        r = T(p.mb + q.mb, p.mt + q.mt)
        for (i, j, k, l), a in p.c.items():
            for (ip, jp, kp, lp), b in q.c.items():
                c = a * b
                ii, jj = (i + ip) % 2, (j + jp) % 2
                for kk, sk in ((k + kp, sum_sign(i, ip)), (abs(k - kp), diff_sign(i, ip, k, kp))):
                    for ll, sl in ((l + lp, sum_sign(j, jp)), (abs(l - lp), diff_sign(j, jp, l, lp))):
                        v = c * sk * sl
                        assert v % 4 == 0
                        r.add((ii, jj, kk, ll), v // 4)
        return r

    def coord(i, j, k, l):
        t = T(k, l)
        t.add((i, j, k, l), 1)
        return t

    cosb, sinb, cost = coord(0, 0, 1, 0), coord(1, 0, 1, 0), coord(0, 0, 0, 1)

    def d_beta(p):
        r = T(p.mb, p.mt)
        for (i, j, k, l), v in p.c.items():
            r.add((0, j, k, l), k * v) if i == 1 else r.add((1, j, k, l), -k * v)
        return r

    def d_theta(p):
        r = T(p.mb, p.mt)
        for (i, j, k, l), v in p.c.items():
            r.add((i, 0, k, l), l * v) if j == 1 else r.add((i, 1, k, l), -l * v)
        return r

    def div_sin(p, beta):
        r = T(p.mb - 1, p.mt) if beta else T(p.mb, p.mt - 1)
        lines = {}
        for (i, j, k, l), v in p.c.items():
            if (i if beta else j) == 1:
                lines.setdefault((j, l) if beta else (i, k), {})[k if beta else l] = v
        top_degree = (p.mb if beta else p.mt) - 1
        for key, f in lines.items():
            s = {}
            for n in range(max(f) - 1, -1, -1):
                s[n] = f.get(n + 1, 0) + s.get(n + 2, 0)
                if n <= top_degree and s[n]:
                    w = (1 if n == 0 else 2) * s[n]
                    r.add((0, key[0], n, key[1]) if beta else (key[0], 0, key[1], n), w)
        return r

    def lin(*terms):
        r = T(max(t.mb for _, t in terms), max(t.mt for _, t in terms))
        for c, t in terms:
            for key, v in t.c.items():
                r.add(key, c * v)
        return r

    def cc(x):
        return mul(cosb, mul(cosb, x))

    q0, q1, q2 = div_sin(u0, True), div_sin(u1, True), div_sin(u2, True)
    g = {"00": cc(lin((1, mul(cosb, d_beta(u0))), (-1, mul(sinb, u0)))),
         "01": cc(lin((1, d_theta(q0)), (-1, q1))), "02": lin((-1, cc(q2))),
         "10": cc(lin((1, mul(cosb, d_beta(u1))), (-1, mul(sinb, u1)))),
         "11": cc(lin((1, d_theta(q1)), (1, q0))),
         "12": lin((-1, cc(mul(cost, div_sin(q2, False))))),
         "20": cc(lin((1, mul(cosb, d_beta(u2))), (-1, mul(sinb, u2)))),
         "21": cc(d_theta(q2)),
         "22": lin((1, cc(q0)), (1, cc(mul(cost, div_sin(q1, False)))))}
    den = d * sc * 22
    ok = True
    for name, t in g.items():
        for a, b in ORDERS:
            if any(k > 2 * M + 4 or l > 2 * L + 4 for (_, _, k, l) in t.c):
                ok = False
            exact = Fraction(sum(abs(v) * k ** a * l ** b for (_, _, k, l), v in t.c.items()), den)
            if exact != sums_moments[name, a, b]:
                ok = False
                print("moment mismatch", name, a, b)
    print("exact tables reproduce the 54 moments:", ok)
    return ok


def main():
    sums, scale = column_sums()
    data = {"radial": [str(sums[("radial", j, e, a)]) for j in range(L + 1) for e in range(5)
                       for a in range(3)],
            "swirl": [str(sums[("swirl", l, e, a)]) for l in range(L) for e in range(3)
                      for a in range(3)]}
    mom = moments(sums, scale)
    print("entry  (a,b)  moment          bound (6 digits)  relative slack")
    for name in ["00", "01", "02", "10", "11", "12", "20", "21", "22"]:
        for a, b in ORDERS:
            q = upper_six(mom[name, a, b])
            print(f"G{name}  ({a},{b})  {float(mom[name, a, b]):.10g}  {q}  "
                  f"{float((q - mom[name, a, b]) / mom[name, a, b]):.2e}")
    if "--lean-bounds" in sys.argv:
        for name in ["00", "01", "02", "10", "11", "12", "20", "21", "22"]:
            for a, b in ORDERS:
                q = upper_six(mom[name, a, b])
                print(f"  | {name[0]}, {name[1]}, {a}, {b} => {q.numerator} / {q.denominator}")
    if "--tables" in sys.argv:
        if not exact_tables_check(mom):
            sys.exit(1)
    if "--write" in sys.argv:
        with open(OUT, "w") as f:
            json.dump(data, f, separators=(",", ":"))
            f.write("\n")
        print("wrote", OUT)
    else:
        stored = json.load(open(OUT))
        if stored != data:
            print("GradientColumnSums.json differs from the recomputed sums")
            sys.exit(1)
        print("GradientColumnSums.json agrees with the recomputed sums")


if __name__ == "__main__":
    main()
