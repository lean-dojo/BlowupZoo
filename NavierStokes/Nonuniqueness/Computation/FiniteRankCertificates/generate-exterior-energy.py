#!/usr/bin/env python3
"""Writes the Lean data of the exterior energy of the intermediate tables (exact integers).

Reads the hex rows of the intermediate table (Profile/FiniteRank/Data/intermediate-table-c<k>.hex)
and writes, in the directory of the Lean sources (Profile/FiniteRank):

* Data/exterior-<name>.hex and ExteriorLiteralsData.lean: the five packed literals of
  `ExteriorLiterals` (the moments J_n = int_{beta1}^{pi/2} cos(2 n beta), n <= 600, and
  mu_e = 1 / (1 - 4 e^2), e <= 300, rounded to 2^-56; J_0 = pi/4 - arctan(5/27) from mpmath at 60
  digits), one hex_rows% row each, the entries offset so that the biased slots of hex_rows% are
  the slots of the literal;
* ExteriorValues/Field<j>.lean, j < 19: `extValue exteriorLiterals j k = v` and the absolute
  coefficient sums `coeffAbsSumNat j k = S` for k = 0, 1, 2, both by `decide +kernel`;
* ExteriorValues.lean: the tables of the values and sums and their equations.

The values are the exact integers of the program of ExteriorProgram.lean (Python integers), and
the report prints the bound sum_k (v + 2^59 S^2) / 2^174 * 22^3 of the exterior energy per field.

Usage: generate-exterior-energy.py --lean DIR [--procs 4]
(DIR is Profile/FiniteRank.)
"""
import argparse
import sys
import textwrap
from multiprocessing import Pool
from pathlib import Path

import mpmath

sys.set_int_max_str_digits(0)
W = 56
K, LT, F = 300, 150, 19
HEADER = """/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/
"""


def theorem_doc(text):
    """Wrap a declaration docstring without splitting inline code."""
    parts = text.split('`')
    for i in range(1, len(parts), 2):
        parts[i] = parts[i].replace(' ', '\u00a0')
    text = '`'.join(parts)
    return textwrap.fill(f'/-- {text} -/', 100, break_long_words=False,
                         break_on_hyphens=False).replace('\u00a0', ' ') + '\n'


def read_hex(path, q):
    rows = []
    for line in open(path):
        line = line.strip()
        pos, row = 0, []
        while pos < len(line):
            n = int(line[pos], 16)
            pos += 1
            if n == 0:
                n = int(line[pos:pos + 3], 16)
                pos += 3
            z = int(line[pos:pos + n], 16)
            pos += n
            row.append(z // 2 if z % 2 == 0 else -(z + 1) // 2)
        assert len(row) == q
        rows.append(row)
    return rows


def load_hex():
    import importlib.util
    path = Path(__file__).resolve().parent.parent / "CaptureCertificates" / "capture_hex.py"
    spec = importlib.util.spec_from_file_location("capture_hex", path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def rnd(num, den):
    return (2 * num + den) // (2 * den)


def moments():
    a, b = 1, 0
    jhat = [None] * (2 * K + 1)
    mpmath.mp.dps = 60
    jhat[0] = int(mpmath.nint((mpmath.pi / 4 - mpmath.atan(mpmath.mpf(5) / 27)) * 2 ** W))
    p = 1
    for n in range(1, 2 * K + 1):
        a, b = -135 * a - 352 * b, 352 * a - 135 * b
        p *= 377
        jhat[n] = rnd(-(2 ** W) * b, 2 * n * p)
    muhat = [2 ** W] + [-rnd(2 ** W, 4 * e * e - 1) for e in range(1, 2 * LT + 1)]
    return jhat, muhat




def ext_value(args):
    j, k, rows, jhat, muhat = args
    C = [[rows[m][150 * j + l] for l in range(LT)] for m in range(K + 1)]
    sg, dl = (1, -1, -1)[k], (0, 0, 1)[k]
    M = [[muhat[abs(l - lp)] + sg * muhat[l + lp + dl] for lp in range(LT)] for l in range(LT)]
    Jm = [[jhat[abs(m - mp)] + jhat[m + mp] for mp in range(K + 1)] for m in range(K + 1)]
    Mt = list(zip(*M))
    Ct = list(zip(*C))
    tot = 0
    for m in range(K + 1):
        A = [sum(x * y for x, y in zip(C[m], Mt[lp])) for lp in range(LT)]
        Jr = Jm[m]
        B = [sum(x * y for x, y in zip(Jr, Ct[lp])) for lp in range(LT)]
        tot += sum(x * y for x, y in zip(A, B))
    s = sum(abs(x) for row in C for x in row)
    return j, k, tot, s


def main():
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--lean", required=True)
    ap.add_argument("--procs", type=int, default=4)
    args = ap.parse_args()
    lean = Path(args.lean)
    rows = [read_hex(lean / "Data" / f"intermediate-table-c{k}.hex", F * LT) for k in range(3)]
    jhat, muhat = moments()
    bJ, bM = 2 ** 64, 2 ** 90
    hexw = load_hex()
    bJ, bM = 2 ** 64, 2 ** 90
    slots = {
        "jSym": (66, [jhat[abs(d - 300)] + bJ for d in range(601)]),
        "jPos": (66, [jhat[n] + bJ for n in range(601)]),
        "muSym": (92, [muhat[abs(d - 149)] + bM for d in range(299)]),
        "muPos": (92, [muhat[e] + bM for e in range(301)]),
        "muNeg": (92, [bM - muhat[e] for e in range(301)]),
    }
    for name, (w, vals) in slots.items():
        assert all(0 <= v < 2 ** w for v in vals)
        hexw.write_rows(str(lean / "Data" / f"exterior-{name.lower()}.hex"),
                        [[v - 2 ** (w - 1) for v in vals]])
    body = [HEADER, "module\n",
            "public import NavierStokes.Nonuniqueness.Profile.FiniteRank.ExteriorProgram",
            "public import CAS.Numerics.CompactRows\n",
            "/-!\n# The literals of the exterior program\n\nThe moments `J_n` (`n ≤ 600`) and "
            "`μ_e` (`e ≤ 300`) rounded to `2^-56`, packed as in\n`ExteriorLiterals`, one row of "
            "`hex_rows%` each; written by\n"
            "`Computation/FiniteRankCertificates/generate-exterior-energy.py`.\n-/\n",
            "@[expose] public section\n",
            "namespace NavierStokes.Nonuniqueness.FiniteRank\n",
            "open CAS.Numerics\n"]
    for name, (w, vals) in slots.items():
        body += [f"/-- The row of the literal `{name}`. -/",
                 f"def exteriorRow{name[0].upper() + name[1:]} : Binary64WordTree 1 :=",
                 f"  hex_rows% {w} {len(vals)} (include_str \"Data/exterior-{name.lower()}.hex\")\n"]
    body += ["/-- The literals of the exterior program. -/",
             "def exteriorLiterals : ExteriorLiterals where"]
    for name in slots:
        body.append(f"  {name} := exteriorRow{name[0].upper() + name[1:]}.getNat 0")
    body += ["\nend NavierStokes.Nonuniqueness.FiniteRank\n"]
    (lean / "ExteriorLiteralsData.lean").write_text("\n".join(body))
    tasks = [(j, k, rows[k], jhat, muhat) for j in range(F) for k in range(3)]
    with Pool(args.procs) as pool:
        res = pool.map(ext_value, tasks)
    vals = {(j, k): (v, s) for j, k, v, s in res}
    out = lean / "ExteriorValues"
    out.mkdir(exist_ok=True)
    totals = []
    for j in range(F):
        lines = [HEADER, "module\n",
                 "public import NavierStokes.Nonuniqueness.Profile.FiniteRank."
                 "ExteriorLiteralsData\n",
                 f"/-!\n# The exterior program of the field {j}\n-/\n",
                 "@[expose] public section\n",
                 "set_option Elab.async false\n",
                 "namespace NavierStokes.Nonuniqueness.FiniteRank\n"]
        for k in range(3):
            v, s = vals[(j, k)]
            lines.append(theorem_doc(
                f'The integer exterior quadratic program of intermediate-table field `{j}`, '
                f'component `{k}`, has the displayed stored value.') + f"theorem extValue_{j}_{k} :\n    extValue exteriorLiterals {j} {k} =\n"
                         f"      {v} := by\n  decide +kernel\n")
            lines.append(theorem_doc(
                f'The absolute coefficient numerators of intermediate-table field `{j}`, '
                f'component `{k}`, sum to the displayed natural number over 301 radial and '
                f'150 angular indices.') + f"theorem coeffAbsSumNat_{j}_{k} : coeffAbsSumNat {j} {k} = {s} := by\n"
                         "  decide +kernel\n")
        lines.append("end NavierStokes.Nonuniqueness.FiniteRank\n")
        (out / f"Field{j}.lean").write_text("\n".join(lines))
        tot = sum((vals[(j, k)][0] + 2 ** 59 * vals[(j, k)][1] ** 2) for k in range(3))
        totals.append(tot)
        print(j, "bound", float(tot) / 2 ** 174 * 22 ** 3,
              "values", [float(vals[(j, k)][0]) / 2 ** 174 * 22 ** 3 for k in range(3)], flush=True)

    write_collector(lean, vals)
    print("total bound", float(sum(totals)) / 2 ** 174 * 22 ** 3)


def write_collector(lean, vals):
    mod = "NavierStokes.Nonuniqueness.Profile.FiniteRank"
    lines = [HEADER, "module\n"]
    lines += [f"public import {mod}.ExteriorValues.Field{j}" for j in range(F)]
    lines += ["import Mathlib.Tactic.FinCases", "",
              "/-!\n# The values of the exterior program\n\nThe values `extValue exteriorLiterals j k` "
              "and the sums `coeffAbsSumNat j k` of the 19 fields\n(the modules `ExteriorValues.Field<j>`) "
              "as tables.\n-/\n",
              "@[expose] public section\n",
              "namespace NavierStokes.Nonuniqueness.FiniteRank\n",
              "/-- The values of the exterior program. -/",
              "def extValueTable : Fin 19 → Fin 3 → ℤ := !["]
    for j in range(F):
        sep = "," if j < F - 1 else "]"
        lines.append("  ![" + ",\n    ".join(str(vals[(j, k)][0]) for k in range(3)) + "]" + sep)
    lines += ["", "/-- The absolute coefficient sums. -/",
              "def coeffAbsSumTable : Fin 19 → Fin 3 → ℕ := !["]
    for j in range(F):
        sep = "," if j < F - 1 else "]"
        lines.append("  ![" + ", ".join(str(vals[(j, k)][1]) for k in range(3)) + "]" + sep)
    def exacts(name):
        out, cur = [], "  exacts ["
        names = [f"{name}_{j}_{k}" for j in range(F) for k in range(3)]
        for i, n in enumerate(names):
            piece = n + (", " if i < len(names) - 1 else "]")
            if len(cur) + len(piece) > 99:
                out.append(cur.rstrip())
                cur = "    "
            cur += piece
        out.append(cur)
        return out
    lines += ["", theorem_doc(
        'For each of the 19 intermediate-table fields and three components, `extValueTable` '
        'stores the integer exterior quadratic program.') + "theorem extValue_eq_table (j : Fin 19) (k : Fin 3) :",
              "    extValue exteriorLiterals j k = extValueTable j k := by",
              "  fin_cases j <;> fin_cases k"] + exacts("extValue")
    lines += ["", theorem_doc(
        'For each of the 19 intermediate-table fields and three components, `coeffAbsSumTable` '
        'stores the absolute sum of the 301 by 150 coefficient numerators.') +
        "theorem coeffAbsSumNat_eq_table (j : Fin 19) (k : Fin 3) :",
              "    coeffAbsSumNat j k = coeffAbsSumTable j k := by",
              "  fin_cases j <;> fin_cases k"] + exacts("coeffAbsSumNat")
    lines += ["", "end NavierStokes.Nonuniqueness.FiniteRank", ""]
    (lean / "ExteriorValues.lean").write_text("\n".join(lines))


if __name__ == "__main__":
    main()
