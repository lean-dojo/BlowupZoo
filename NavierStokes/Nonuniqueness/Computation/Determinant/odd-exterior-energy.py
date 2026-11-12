#!/usr/bin/env python3
"""Writes the Lean data of the exterior energy of the odd tables P (exact integers).

Reads the rows of the table P (Data/residual-p/c<k>-<part>.hex next to this script, the stored
values at 2^-28, i.e. the Lean slots at 2^-37 divided by 2^9) and writes, in the directory of the
Lean sources (Determinant):

* Data/odd-exterior-jpos.hex, Data/odd-exterior-jneg.hex and OddExteriorLiteralsData.lean: the
  moments J_n = int_{beta1}^{pi/2} cos(2 n beta), n <= 601, rounded to 2^-56 (J_0 = pi/4 -
  arctan(5/27) from mpmath at 60 digits), as the slots J_n + 2^64 and 2^64 - J_n of width 66,
  one hex_rows% row each (the entries offset so that the biased slots of hex_rows% are the
  slots of the literal);
* OddExteriorValues/Field<a>.lean, a < 25: `oddExtValue a k = v` for k = 0, 1, 2 by
  `decide +kernel`;
* OddExteriorValues.lean: the table of the values and its equation.

The values are the exact integers of the program of OddExteriorProgram.lean (Python integers):
with C_{ml} the slot 150 a + l of the row m of the component k of P,
sum_m sum_l' (sum_l C_{ml} M(l, l')) (sum_m' J(m, m') C_{m'l'}) with
M(l, l') = mu_{|l - l'|} + s_k mu_{l + l' + d_k}, (s, d) = (1, 1), (-1, 1), (-1, 2), and
J(m, m') = J_{|m - m'|} - J_{m + m' + 1}. The report prints the bound
22^3 sum_k (v + 2^133) / 2^188 of the exterior energy per field.

Usage: odd-exterior-energy.py --lean DIR [--procs 4]
(DIR is Determinant.)
"""
import argparse
import sys
from multiprocessing import Pool
from pathlib import Path

import mpmath

sys.set_int_max_str_digits(0)
W = 56
K, LT, F = 300, 150, 25
HERE = Path(__file__).resolve().parent
HEADER = """/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/
"""


def parse_hex_row(s):
    out, i = [], 0
    while i < len(s):
        n = int(s[i], 16)
        i += 1
        if n == 0:
            n = int(s[i:i + 3], 16)
            i += 3
        z = int(s[i:i + n], 16)
        i += n
        out.append(z // 2 if z % 2 == 0 else -(z + 1) // 2)
    return out


def load_p(c):
    rows = {}
    for part in range(31):
        lines = open(HERE / "Data" / "residual-p" / f"c{c}-{part:02d}.hex").read().split()
        for i, ln in enumerate(lines):
            rows[10 * part + i] = [v << 9 for v in parse_hex_row(ln)]
    return [rows[m] for m in range(K + 1)]


def load_hex():
    import importlib.util
    path = HERE.parent / "CaptureCertificates" / "capture_hex.py"
    spec = importlib.util.spec_from_file_location("capture_hex", path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def rnd(num, den):
    return (2 * num + den) // (2 * den)


def moments():
    a, b = 1, 0
    jhat = [None] * (2 * K + 2)
    mpmath.mp.dps = 60
    jhat[0] = int(mpmath.nint((mpmath.pi / 4 - mpmath.atan(mpmath.mpf(5) / 27)) * 2 ** W))
    p = 1
    for n in range(1, 2 * K + 2):
        a, b = -135 * a - 352 * b, 352 * a - 135 * b
        p *= 377
        jhat[n] = rnd(-(2 ** W) * b, 2 * n * p)
    muhat = [2 ** W] + [-rnd(2 ** W, 4 * e * e - 1) for e in range(1, 2 * LT + 1)]
    return jhat, muhat


ROWS, JH, MH = None, None, None


def init():
    global ROWS, JH, MH
    ROWS = [load_p(c) for c in range(3)]
    JH, MH = moments()


def ext_value(args):
    a, k = args
    C = [[ROWS[k][m][150 * a + l] for l in range(LT)] for m in range(K + 1)]
    sg, dl = (1, -1, -1)[k], (1, 1, 2)[k]
    M = [[MH[abs(l - lp)] + sg * MH[l + lp + dl] for lp in range(LT)] for l in range(LT)]
    Jm = [[JH[abs(m - mp)] - JH[m + mp + 1] for mp in range(K + 1)] for m in range(K + 1)]
    Mt, Ct = list(zip(*M)), list(zip(*C))
    tot = 0
    for m in range(K + 1):
        A = [sum(x * y for x, y in zip(C[m], Mt[lp])) for lp in range(LT)]
        B = [sum(x * y for x, y in zip(Jm[m], Ct[lp])) for lp in range(LT)]
        tot += sum(x * y for x, y in zip(A, B))
    s = sum(abs(x) for row in C for x in row)
    return a, k, tot, s


def main():
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--lean", required=True)
    ap.add_argument("--procs", type=int, default=4)
    args = ap.parse_args()
    lean = Path(args.lean)
    jhat, muhat = moments()
    hexw = load_hex()
    bJ = 2 ** 64
    slots = {
        "jPos": [jhat[n] + bJ for n in range(2 * K + 2)],
        "jNeg": [bJ - jhat[n] for n in range(2 * K + 2)],
    }
    for name, vals in slots.items():
        assert all(0 <= v < 2 ** 66 for v in vals)
        hexw.write_rows(str(lean / "Data" / f"odd-exterior-{name.lower()}.hex"),
                        [[v - 2 ** 65 for v in vals]])
    body = [HEADER, "module\n",
            "public import NavierStokes.Nonuniqueness.Profile.FiniteRank."
            "ExteriorLiteralsData\n",
            "/-!\n# The literals of the odd exterior program\n\nThe moments `J_n` (`n ≤ 601`) "
            "rounded to `2^-56` as the slots `Ĵ_n + 2^64` and `2^64 - Ĵ_n`\nof width `66`, one "
            "row of `hex_rows%` each; `oddJLiterals` are the literals of the even\nprogram with "
            "the first row as `jPos`. Written by\n"
            "`Computation/Determinant/odd-exterior-energy.py`.\n-/\n",
            "@[expose] public section\n",
            "namespace NavierStokes.Nonuniqueness.Determinant\n",
            "open CAS.Numerics\n"]
    for name in slots:
        cap = name[0].upper() + name[1:]
        body += [f"/-- The row of the literal `{name}` of the odd moments. -/",
                 f"def oddExteriorRow{cap} : Binary64WordTree 1 :=",
                 f"  hex_rows% 66 {2 * K + 2} (include_str \"Data/odd-exterior-{name.lower()}.hex\")\n"]
    body += ["/-- The literals of the even exterior program with the moments `Ĵ_n + 2^64`, "
             "`n ≤ 601`, in\nthe row `jPos`. -/",
             "def oddJLiterals : FiniteRank.ExteriorLiterals :=",
             "  { FiniteRank.exteriorLiterals with jPos := oddExteriorRowJPos.getNat 0 }\n",
             "/-- The row of the slots `2^64 - Ĵ_n`, `n ≤ 601`. -/",
             "def oddJNeg : ℕ := oddExteriorRowJNeg.getNat 0\n",
             "end NavierStokes.Nonuniqueness.Determinant\n"]
    (lean / "OddExteriorLiteralsData.lean").write_text("\n".join(body))
    tasks = [(a, k) for a in range(F) for k in range(3)]
    with Pool(args.procs, initializer=init) as pool:
        res = pool.map(ext_value, tasks, chunksize=1)
    vals = {(a, k): (v, s) for a, k, v, s in res}
    assert all(s <= 2 ** 37 for v, s in vals.values())
    out = lean / "OddExteriorValues"
    out.mkdir(exist_ok=True)
    bounds = []
    for a in range(F):
        lines = [HEADER, "module\n",
                 "public import NavierStokes.Nonuniqueness.Determinant.OddExteriorProgram\n",
                 f"/-!\n# The odd exterior program of the field {a}\n-/\n",
                 "@[expose] public section\n",
                 "set_option Elab.async false\n",
                 "namespace NavierStokes.Nonuniqueness.Determinant\n"]
        for k in range(3):
            lines.append(f"/-- The exact exterior-program integer for field {a}, "
                         f"{('radial', 'polar', 'swirl')[k]} component {k}, contracts\n"
                         "its 301 by 150 table integers against rounded radial difference moments and angular\n"
                         f"{('sum', 'difference', 'difference')[k]} moments with shift "
                         f"{1 if k < 2 else 2}. The real energy bound additionally needs\n"
                         "the moment-error allowance and scaling. -/\n"
                         f"theorem oddExtValue_{a}_{k} :\n    oddExtValue {a} {k} =\n"
                         f"      {vals[(a, k)][0]} := by\n  decide +kernel\n")
        lines.append("end NavierStokes.Nonuniqueness.Determinant\n")
        (out / f"Field{a}.lean").write_text("\n".join(lines))
        b = sum(vals[(a, k)][0] + 2 ** 133 for k in range(3)) / 2 ** 188 * 22 ** 3
        bounds.append(b)
        print(a, "bound", b, "values",
              [float(vals[(a, k)][0]) / 2 ** 188 * 22 ** 3 for k in range(3)], flush=True)
    imports = [f"public import NavierStokes.Nonuniqueness.Determinant.OddExteriorValues."
               f"Field{a}" for a in range(F)]
    lines = [HEADER, "module\n"] + imports + ["import Mathlib.Tactic.FinCases\n",
             "/-!\n# The values of the odd exterior program\n\nThe values "
             "`oddExtValue a k` of the 25 fields (the modules `OddExteriorValues.Field<a>`)\n"
             "as a table.\n-/\n",
             "@[expose] public section\n",
             "namespace NavierStokes.Nonuniqueness.Determinant\n",
             "/-- The values of the odd exterior program. -/",
             "def oddExtValueTable : Fin 25 → Fin 3 → ℤ := !["]
    rows = []
    for a in range(F):
        rows.append("  ![" + ",\n    ".join(str(vals[(a, k)][0]) for k in range(3)) + "]")
    lines.append(",\n".join(rows) + "]\n")
    names = ", ".join(f"oddExtValue_{a}_{k}" for a in range(F) for k in range(3))
    # wrap the exacts list
    words, cur, wrapped = names.split(", "), "", []
    for w in words:
        if len(cur) + len(w) + 2 > 92:
            wrapped.append(cur.rstrip())
            cur = ""
        cur += w + ", "
    wrapped.append(cur.rstrip(", "))
    lines += ["/-- For every field `a : Fin 25` and component `k : Fin 3`, the stored integer table is exactly the\n"
              "odd exterior program value, collecting all 75 component certificates. -/",
              "theorem oddExtValue_eq_table (a : Fin 25) (k : Fin 3) :",
              "    oddExtValue a k = oddExtValueTable a k := by",
              "  fin_cases a <;> fin_cases k",
              "  exacts [" + "\n    ".join(wrapped) + "]\n",
              "end NavierStokes.Nonuniqueness.Determinant\n"]
    (lean / "OddExteriorValues.lean").write_text("\n".join(lines))
    print("max bound", max(bounds), "sum", sum(bounds))


if __name__ == "__main__":
    main()
