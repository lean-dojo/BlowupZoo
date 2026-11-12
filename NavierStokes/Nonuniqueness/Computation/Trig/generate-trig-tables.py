#!/usr/bin/env python3
"""Generate the stored sine and cosine tables of the Hou-Wang-Yang certificates.

The tables are the values of `CAS.Numerics.trigTable N p` (Lean module
TrigTable). This script repeats its integer arithmetic step by step, so its output equals the Lean values
exactly; the Lean certificates check that equality entry by entry, and the error bounds come
from the Lean soundness theorems. As an independent check every entry is compared with
mpmath at 320 bits and must lie within 1 of the scaled cosine and sine.

Tables (p = 62, entry k holds 2^p cos and 2^p sin of the angle):
  trig-pi-606.hex   k pi / 1212, k = 0..2424  (beta nodes of the exact residual rule, M = 300)
  trig-pi-612.hex   k pi / 1224, k = 0..2448  (theta nodes of the exact residual rule, L = 150)
  trig-pi-2406.hex  k pi / 4812, k = 0..9624  (beta nodes of the exact residual rule, M = 1200)
  trig-pi-1806.hex  k pi / 3612, k = 0..7224  (beta nodes of the odd-field residual rules of the
                    determinant route, 300 x 150 fields on the M = 1200 candidate)
  trig-pi-304.hex   k pi / 608, k = 0..1216   (beta nodes of the odd-field energy rules of the
                    determinant route, 300 x 150 fields)

The residual rule of a candidate with M radial and L angular modes has 2M + 6 intervals in beta
and 612 in theta, so that it integrates the square of the residual, which has degrees 4M + 10
and 4L + 10, exactly.

Each entry is two 64-bit words, cosine then sine, each the integer plus 2^63, written as 16
lowercase hexadecimal digits with no separators. The words are offset integers, not binary64
encodings. provenance.json beside the tables records each file's SHA-256, p, the grid and the
generator command.

Usage, from the repository root:
  python3 -B NavierStokes/Nonuniqueness/Computation/Trig/generate-trig-tables.py
      regenerates every table and provenance.json in memory and compares them byte for byte
      with the tracked files (the default, --check); it exits with status 1 on a difference.
  python3 -B NavierStokes/Nonuniqueness/Computation/Trig/generate-trig-tables.py --write
      writes the tables and provenance.json.
"""

import argparse
import hashlib
import json
import os
import sys

import mpmath

P = 62
OFFSET = 1 << 63


def atan_inv_fixed(W, m, n):
    u, s = W // m, 0
    for i in range(n):
        t = u // (2 * i + 1)
        s = s + t if i % 2 == 0 else s - t
        u = u // (m * m)
    return s


def pi_fixed(w):
    n = w // 4 + 2
    W = 1 << w
    return 4 * (4 * atan_inv_fixed(W, 5, n) - atan_inv_fixed(W, 239, n))


def trig_degree(w):
    t, d, f = 1 << w, 0, 1
    for _ in range(w):
        if t <= f:
            return d
        f, d = f * (d + 2), d + 1
    return d


def trig_taylor(w, X, d):
    W = 1 << w
    t, c, s = W, W, 0
    for j in range(d):
        u = t * X // W // (j + 1)
        r = (j + 1) % 4
        if r == 0:
            c += u
        elif r == 1:
            s += u
        elif r == 2:
            c -= u
        else:
            s -= u
        t = u
    return c, s


def trig_guard(p):
    return (p.bit_length() - 1 if p > 0 else 0) + 8


def round_shift(g, c):
    return (c + (1 << (g - 1))) // (1 << g)


def trig_pi_octant(N, p, m):
    g = trig_guard(p)
    w = p + g
    P_ = max(pi_fixed(w), 0)
    X = min(m * P_ // (2 * N), 1 << w)
    c, s = trig_taylor(w, X, trig_degree(w))
    return round_shift(g, c), round_shift(g, s)


def quarter_turn(q, v):
    c, s = v
    return [(c, s), (-s, c), (-c, -s), (s, -c)][q]


def trig_pi(N, p, k):
    k1 = k % (4 * N)
    r, q = k1 % N, k1 // N
    if 2 * r <= N:
        v = trig_pi_octant(N, p, r)
    else:
        c, s = trig_pi_octant(N, p, N - r)
        v = (s, c)
    return quarter_turn(q, v)


def round_div(num, den):
    return (2 * num + den) // (2 * den)


def words(entries):
    out = []
    for k, (c, s) in enumerate(entries):
        for v in (c, s):
            word = v + OFFSET
            if not 0 <= word < (1 << 64):
                raise ValueError(f'entry {k}: value {v} does not fit a 64-bit offset word')
            out.append(format(word, '016x'))
    return ''.join(out)


def check_values(entries, angle):
    """Largest distance to the 320-bit scaled cosine and sine; every entry must be within 1."""
    mpmath.mp.prec = 320
    worst = 0
    for k, (c, s) in enumerate(entries):
        t = angle(k)
        ec = abs(c - mpmath.mpf(2) ** P * mpmath.cos(t))
        es = abs(s - mpmath.mpf(2) ** P * mpmath.sin(t))
        worst = max(worst, ec, es)
        if ec > 1 or es > 1:
            raise ValueError(f'entry {k} = ({c}, {s}) is not within 1 of the scaled values')
    return worst


COMMAND = ('python3 -B NavierStokes/Nonuniqueness/Computation/Trig/'
           'generate-trig-tables.py --write')


def tables():
    """The five tables as (file name, provenance record, hexadecimal text)."""
    out = []
    for N in (606, 612, 2406, 1806, 304):
        entries = [trig_pi(N, P, k) for k in range(4 * N + 1)]
        worst = check_values(entries, lambda k, N=N: k * mpmath.pi / (2 * N))
        record = {'definition': f'CAS.Numerics.trigTable {N} {P}', 'p': P, 'N': N,
                  'entries': len(entries), 'angle': f'k * pi / (2 * {N}), k = 0..{4 * N}',
                  'largest_error': mpmath.nstr(worst, 6)}
        out.append((f'trig-pi-{N}.hex', record, words(entries)))
    return out


def main():
    parser = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--check', action='store_true',
                      help='compare with the tracked files (the default)')
    mode.add_argument('--write', action='store_true', help='write the tables and provenance')
    parser.add_argument('--directory', default=os.path.join(
        os.path.dirname(os.path.abspath(__file__)), '..', '..', 'Profile', 'Data', 'Trig'),
        help='table directory (default: Profile/Data/Trig)')
    args = parser.parse_args()
    files = {}
    records = []
    for name, record, text in tables():
        data = text.encode('ascii')
        record = {'file': name, 'sha256': hashlib.sha256(data).hexdigest(), **record}
        records.append(record)
        files[name] = data
    provenance = {'format': 'two 64-bit words per entry, cosine then sine, each the integer '
                            'plus 2^63, 16 lowercase hexadecimal digits, no separators',
                  'generator': 'NavierStokes/Nonuniqueness/Computation/Trig/'
                               'generate-trig-tables.py',
                  'command': COMMAND, 'tables': records}
    files['provenance.json'] = (json.dumps(provenance, indent=2) + '\n').encode('ascii')
    if args.write:
        os.makedirs(args.directory, exist_ok=True)
        for name, data in files.items():
            with open(os.path.join(args.directory, name), 'wb') as f:
                f.write(data)
        for record in records:
            print(f"wrote {record['file']}: {record['entries']} entries, "
                  f"largest error {record['largest_error']}")
        return 0
    differences = []
    for name, data in files.items():
        path = os.path.join(args.directory, name)
        if not os.path.exists(path):
            differences.append(f'{name}: missing')
            continue
        with open(path, 'rb') as f:
            if f.read() != data:
                differences.append(f'{name}: differs from the regenerated file')
    for record in records:
        print(f"{record['file']}: {record['entries']} entries, sha256 {record['sha256']}, "
              f"largest error {record['largest_error']}")
    if differences:
        for line in differences:
            print(line, file=sys.stderr)
        return 1
    print('all tracked files equal the regenerated ones')
    return 0


if __name__ == '__main__':
    sys.exit(main())
