#!/usr/bin/env python3
"""The binary64 datum of Burgers/Data.lean: the sine coefficients of sin x exp (cos x).

Since exp (cos x) = I_0(1) + 2 sum_k I_k(1) cos (k x), with I_k the modified Bessel functions,
sin x exp (cos x) = -d/dx exp (cos x) = sum_k 2 k I_k(1) sin (k x). The script computes
b_k = 2 k I_k(1) for k = 0, ..., N - 1 from the series I_k(1) = sum_j 1 / (4^j 2^k j! (j + k)!)
in exact arithmetic, rounds each to the nearest binary64 value and prints the bit patterns as the
Lean list `sineExpCosCoefficients`. With an argument it also writes the slope coefficients
k b_k, exact fractions, one per line, which FloatLib's scripts/coeff_cert.py reads:

  python3 -I Burgers/sine_exp_cos.py slopes.txt
  python3 <FloatLib>/scripts/coeff_cert.py slopes.txt --lower -1.000000000001 \
      -o Burgers/SineExpCosLower.txt

The second command needs python-flint or mpmath for a bound this tight.
"""
import math
import struct
import sys
from fractions import Fraction

N = 17
TERMS = 40


def bessel_i(k):
    """I_k(1) to about 10^-70, far below the binary64 spacing of the values."""
    return sum(Fraction(1, 4 ** j * 2 ** k * math.factorial(j) * math.factorial(j + k))
               for j in range(TERMS))


values = [float(2 * k * bessel_i(k)) for k in range(N)]
bits = [struct.unpack('<Q', struct.pack('<d', v))[0] for v in values]
rows = [', '.join(f'0x{b:016X}' for b in bits[i:i + 4]) for i in range(0, N, 4)]
print('[' + ',\n    '.join(rows) + '].map Model.ofNatBits')
if len(sys.argv) > 1:
    with open(sys.argv[1], 'w', encoding='utf-8') as out:
        for k, v in enumerate(values):
            out.write(f'{k * Fraction(v)}\n')
