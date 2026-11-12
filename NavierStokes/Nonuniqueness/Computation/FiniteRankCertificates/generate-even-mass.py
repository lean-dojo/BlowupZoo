#!/usr/bin/env python3
"""Generate the mass map-norm certificate of the stored even fields (Profile/FiniteRank/EvenMass).

Usage: generate-even-mass.py STAGE... --probe-dir DIR

Stages: `columns` writes the stored chunks of the integer Gram matrices `massHatPlus` and their
checks; `rows` writes the row checks from the exact weighted row Gram matrices printed by the
compiled Lean probe (files single_*.out in DIR, one matrix per row `a`); `design` computes the
matrix `Z`, the center of the ball Gram matrix, the constants and the two exact `LDLᵀ` factors
(written to DIR/even-mass-design.json); `final` writes MapData, MapChecks, CaptureCheck and Final.
"""
import argparse
import json
import math
import sys
import textwrap
from fractions import Fraction as Fr
from pathlib import Path

HERE = Path(__file__).resolve().parent
WT = HERE.parents[3]
HW = WT / 'NavierStokes/Nonuniqueness'
DIR = WT / 'NavierStokes/Nonuniqueness/Profile/FiniteRank/EvenMass'
NS = 'NavierStokes.Nonuniqueness.FiniteRank.EvenMass'
P = 'NavierStokes.Nonuniqueness.Profile'
HDR = '''/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

'''
CH = 8
NCH = (150 + CH - 1) // CH
RANGES = [(1 + 4 * t, 4) for t in range(75)] + [(301, 3)]   # rows 1..303
R = 256
SCR = None   # the probe directory


def theorem_doc(text):
    """Wrap a declaration docstring without splitting inline code."""
    parts = text.split('`')
    for i in range(1, len(parts), 2):
        parts[i] = parts[i].replace(' ', '\u00a0')
    text = '`'.join(parts)
    return textwrap.fill(f'/-- {text} -/', 100, break_long_words=False,
                         break_on_hyphens=False).replace('\u00a0', ' ') + '\n'


def wrap_list(names, indent='  '):
    rows, cur = [], indent + '['
    for i, nm in enumerate(names):
        piece = nm + (', ' if i < len(names) - 1 else ']')
        if len(cur) + len(piece.rstrip()) > 100:
            rows.append(cur.rstrip())
            cur = indent
        cur += piece
    rows.append(cur)
    return '\n'.join(rows)


def columns():
    for c in range(3):
        defs = []
        for k in range(NCH):
            s, n = CH * k, min(CH, 150 - CH * k)
            defs.append(f'/-- Columns `{s}` to `{s + n - 1}` of component `{c}`. -/\n'
                        f'def massChunk{c}_{k} : ℕ :=\n'
                        f'  nat_literal% (massHatChunkBuild {c} {s} {n})\n\n')
        names = [f'massChunk{c}_{k}' for k in range(NCH)]
        (DIR / f'Columns{c}.lean').write_text(
            HDR + f'public import {P}.FiniteRank.MassMomentColumns\n'
            'public import CAS.Numerics.NatLiteral\n'
            f'meta import {P}.FiniteRank.MassMomentColumns\n\n'
            f'/-!\n# The integer Gram matrix of component {c}\n\n'
            f'The columns of `massHat {c}`, reversed, in chunks of eight columns computed during\n'
            'elaboration.\n-/\n\n@[expose] public section\n\n' + f'namespace {NS}\n\n'
            'open CAS.Numerics NavierStokes.Nonuniqueness.FiniteRank\n\n'
            + ''.join(defs) + f'/-- The chunks of component `{c}`. -/\ndef massChunks{c} : List ℕ :=\n'
            + wrap_list(names) + '\n\n' + f'end {NS}\n')
    (DIR / 'Columns.lean').write_text(
        HDR + ''.join(f'public import {P}.FiniteRank.EvenMass.Columns{c}\n' for c in range(3)) +
        '\n/-!\n# The stored columns of the integer Gram matrices\n\n'
        'Column `l\'` of component `c` is slot `l\' % 8` of chunk `l\' / 8`.\n-/\n\n'
        '@[expose] public section\n\n' + f'namespace {NS}\n\n'
        'open CAS.Numerics\n\n'
        '/-- The chunks of component `c`. -/\n'
        'def massChunks (c : ℕ) : List ℕ :=\n'
        '  cond (Nat.beq c 0) massChunks0 <| cond (Nat.beq c 1) massChunks1 massChunks2\n\n'
        '/-- The stored column `l\'` of component `c`. -/\n'
        'def massCol (c l\' : ℕ) : ℕ :=\n'
        '  slot (368 * 150) (l\' % 8) ((massChunks c).getD (l\' / 8) 0)\n\n' + f'end {NS}\n')
    head = (HDR + f'public import {P}.FiniteRank.EvenMass.Columns\n\n')
    for c in range(2):
        for h, (q0, n) in enumerate([(0, 10), (10, 9)]):
            (DIR / f'ColumnChecks{c}{h}.lean').write_text(
                head + f'/-!\n# The checks of the stored columns {8 * q0} to {min(150, 8 * (q0 + n)) - 1} '
                f'of component {c}\n\n'
                'The stored chunks hold the columns of `massHatPlus` computed from the rounded\n'
                'coefficients (kernel reduction in one declaration, which shares the coefficients).\n'
                '-/\n\n@[expose] public section\n\n' + f'namespace {NS}\n\n'
                'open CAS.Numerics NavierStokes.Nonuniqueness.FiniteRank\n\n'
                'set_option maxRecDepth 100000 in\n'
                + theorem_doc(
                    f'Stored Gram columns `{8 * q0} ≤ l < {min(150,8*(q0+n))}` of component '
                    f'`{c}` equal `massHatColumn {c} l`, with reversed row order in 368-bit '
                    f'slots.') +
                f'theorem massChunks{c}_check{h} : massChunksCheckOf massChunks{c} {c} {q0} {n} = true := by\n'
                '  decide +kernel\n\n' + f'end {NS}\n')
    for q in range(NCH):
        st, n = CH * q, min(CH, 150 - CH * q)
        (DIR / f'ColumnChecks2_{q:02d}.lean').write_text(
            head + f'/-!\n# The check of the stored columns {st} to {st + n - 1} of component 2\n\n'
            'The stored chunk holds the columns of `massHatPlus` computed from the rounded coefficients\n'
            '(kernel reduction; one chunk per module keeps the kernel cache small).\n-/\n\n'
            '@[expose] public section\n\n' + f'namespace {NS}\n\n'
            'open CAS.Numerics NavierStokes.Nonuniqueness.FiniteRank\n\n'
            'set_option maxRecDepth 100000 in\n'
            + theorem_doc(
                f'Stored columns `{st} ≤ l < {st + n}` of Gram component `2` equal '
                f'`massHatColumn 2 l`, with reversed row order in 368-bit slots.') +
            f'theorem massChunk2_{q}_check : massHatColumnsCheck 2 {st} {n} massChunk2_{q} = true := by\n'
            '  decide +kernel\n\n' + f'end {NS}\n')
    (DIR / 'ConvBound.lean').write_text(
        HDR + f'public import {P}.FiniteRank.MassMomentColumns\n'
        'public import CAS.Numerics.Tactic\n'
        f'meta import {P}.FiniteRank.MassMomentColumns\n\n'
        '/-!\n# The bound of the rounded coefficients\n\n'
        'Every rounded coefficient `massConv c l k` is below `2^68` (`cega [fast]`).\n-/\n\n'
        '@[expose] public section\n\n' + f'namespace {NS}\n\n'
        'open CAS.Numerics NavierStokes.Nonuniqueness.FiniteRank\n\n'
        + theorem_doc(
            'All rounded conversion coefficients `massConv c l k`, for `c < 3`, `l < 150` '
            'and `k < 151`, are below `2^68`.') +
        'theorem massConvBound_check : massConvBoundCheck = true := by\n  cega [fast]\n\n'
        + f'end {NS}\n')


def row_values():
    """The exact weighted row Gram matrices `massRowWeight a * massRowGram a` by row."""
    vals = {}
    for f in sorted(SCR.glob('single_*.out')):
        lines = f.read_text().split('\n')
        for i, l in enumerate(lines):
            if l.startswith('range'):
                _, a0, cnt = l.split()
                assert cnt == '1'
                vals[int(a0)] = [int(x) for x in lines[i + 1].split()]
    assert sorted(vals) == list(range(1, 304)), 'missing rows'
    return vals


def range_sums():
    vals = row_values()
    out = []
    for a0, cnt in RANGES:
        tot = [sum(vals[a0 + n][k] for n in range(cnt)) for k in range(361)]
        out.append([(x + (1 << (R - 1))) >> R for x in tot])
    return out


def rows():
    sums = range_sums()
    imps = (f'public import {P}.FiniteRank.EvenMass.Columns\n'
            f'public import {P}.FiniteRank.MassGramCheck\n'
            f'public import {P}.FiniteRank.EvenInteraction.WideRows\n'
            'public import CAS.Numerics.NatLiteral\n'
            'public import CAS.Numerics.Tactic\n'
            f'meta import {P}.FiniteRank.EvenMass.Columns\n'
            f'meta import {P}.FiniteRank.MassGramCheck\n'
            f'meta import {P}.FiniteRank.EvenInteraction.WideRows\n\n')
    for t, (a0, cnt) in enumerate(RANGES):
        assert all(abs(x) < 2 ** 126 for x in sums[t])
        body = wrap_list([str(x) for x in sums[t]], indent='    ')
        (DIR / f'Rows{t:02d}.lean').write_text(
            HDR + imps +
            f'/-!\n# The mass rows {a0} to {a0 + cnt - 1}\n\n'
            f'The sum of the weighted row Gram matrices of the rows `{a0} ≤ a < {a0 + cnt}` is '
            f'`2^{R}` times\nthe stored matrix within `2^{R}` in every entry (`cega`, by kernel reduction).\n-/\n\n'
            '@[expose] public section\n\n' + f'namespace {NS}\n\n'
            'open CAS.Numerics NavierStokes.Nonuniqueness.FiniteRank\n'
            'open NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction NavierStokes.SpectralProfile\n\n'
            f'/-- The rounded sums of the rows {a0} to {a0 + cnt - 1} in signed slots of width `128`, '
            'slot `19 i + j`. -/\n'
            f'def massRowSums{t:02d} : ℕ :=\n  nat_literal% (biasedPack 128 361 fun n ↦ List.getD\n'
            f'{body}\n    n 0)\n\n'
            + theorem_doc(
                f'For β rows `{a0} ≤ a < {a0 + cnt}`, every entry of the weighted Gram '
                f'partial sum differs from `2^{R}` times its stored signed 128-bit value '
                f'by at most `2^{R}`.') +
            f'theorem massRows{t:02d}_check : massPartialCheck trigTableLiteral606 evenRad evenPol evenSw\n'
            f'    massCol {a0} {cnt} {R} (fun n ↦ signedSlot 128 n massRowSums{t:02d}) = true := by\n'
            '  cega\n\n' + f'end {NS}\n')


def int_list(xs, indent='    '):
    return wrap_list([str(x) for x in xs], indent=indent)


def final():
    d = json.load(open(SCR / 'even-mass-design.json'))
    n = 19
    flat = lambda M: [M[i][j] for i in range(n) for j in range(n)]
    (DIR / 'MapData.lean').write_text(
        HDR + 'public import NavierStokes.Nonuniqueness.Ball.EvenEigenvectorData\n\n'
        '/-!\n# The data of the mass map-norm certificate of the even fields\n\n'
        'The matrix `Z = evenMapZ / 2^40` of the coordinate map, the center `evenGramCenter / 2^60` of '
        'the\nball Gram matrix of the capture vectors, the scales `evenMapLam / 2^108` of the capture\n'
        'eigenvalues, and the factors of the two `LDLᵀ` certificates.\n-/\n\n'
        '@[expose] public section\n\n' + f'namespace {NS}\n\n'
        'open NavierStokes.Nonuniqueness.Ball\n\n'
        '/-- The numerators of `Z` over `2^40`. -/\n'
        f'def evenMapZ (j k : Fin 19) : ℤ := List.getD\n{int_list(flat(d["Zi"]))}\n    (19 * j + k) 0\n\n'
        '/-- The center of the ball Gram matrix of the capture vectors over `2^60`. -/\n'
        f'def evenGramCenter (i j : Fin 19) : ℤ := List.getD\n{int_list(flat(d["Hc"]))}\n    (19 * i + j) 0\n\n'
        '/-- The numerators of the capture eigenvalues over `2^108`. -/\n'
        'def evenMapLam (j : Fin 19) : ℤ := 4095 * evenEigenvalueNumerator j\n\n'
        '/-- The factor of the mass check. -/\n'
        f'def evenMassFactor (i j : Fin 19) : ℤ := List.getD\n{int_list(flat(d["Lm"]))}\n    (19 * i + j) 0\n\n'
        '/-- The weights of the mass check. -/\n'
        f'def evenMassWeights (i : Fin 19) : ℕ := List.getD\n{int_list(d["dm"])}\n    i 0\n\n'
        '/-- The factor of the capture check. -/\n'
        f'def evenCaptureFactor (i j : Fin 19) : ℤ := List.getD\n{int_list(flat(d["Lc"]))}\n    (19 * i + j) 0\n\n'
        '/-- The weights of the capture check. -/\n'
        f'def evenCaptureWeights (i : Fin 19) : ℕ := List.getD\n{int_list(d["dc"])}\n    i 0\n\n'
        f'end {NS}\n')
    rows_imp = ''.join(f'public import {P}.FiniteRank.EvenMass.Rows{t:02d}\n' for t in range(len(RANGES)))
    rows_meta = ''.join(f'meta import {P}.FiniteRank.EvenMass.Rows{t:02d}\n' for t in range(len(RANGES)))
    names = [f'massRowSums{t:02d}' for t in range(len(RANGES))]
    (DIR / 'MapChecks.lean').write_text(
        HDR + rows_imp + f'public import {P}.FiniteRank.EvenMass.MapData\n'
        f'public import CAS.Numerics.MapNormChecks\n'
        f'public import {P}.FiniteRank.MassBound\n\n'
        '/-!\n# The mass check of the even fields\n\n'
        'The stored Gram matrix `evenMassGram` is the sum of the stored partial sums of the rows. The\n'
        '`LDLᵀ` check `evenMass_ldlt` certifies the mass bound of the combinations `Z y`, and\n'
        '`massRowWeight_sum` is the sum of the row weights (kernel reduction).\n-/\n\n'
        '@[expose] public section\n\n' + f'namespace {NS}\n\n'
        'open CAS.Numerics NavierStokes.Nonuniqueness.FiniteRank NavierStokes.SpectralProfile\n'
        'open Finset\n\n'
        '/-- The stored partial sums of the row ranges. -/\n'
        f'def massRowSums (t : ℕ) : ℕ := List.getD\n{wrap_list(names, indent="    ")}\n    t 0\n\n'
        '/-- The stored Gram matrix of the even fields: the sum of the stored partial sums. -/\n'
        'def evenMassGram (i j : ℕ) : ℤ := ∑ t ∈ range 76, signedSlot 128 (19 * i + j) (massRowSums t)\n\n'
        'set_option maxRecDepth 100000 in\n'
        + theorem_doc(
            'The weights `massRowWeight` of the nonzero β rows `1` through `303` sum to '
            'the displayed natural number.') +
        'theorem massRowWeight_sum :\n'
        f'    natSum 303 (fun a ↦ massRowWeight trigTableLiteral606 (a + 1)) = {d["Wsum"]} := by\n'
        '  decide +kernel\n\n'
        'set_option maxRecDepth 100000 in\n'
        + theorem_doc(
            'The stored LDLᵀ factor and weights certify nonnegativity of the mass-map '
            'residual matrix for the 19 even fields and coordinate map `evenMapZ / 2^40`.') +
        'theorem evenMass_ldlt : ldltCheck (massMapMatrix (fun j k ↦ evenMapZ j k)\n'
        f'    (fun i j ↦ evenMassGram i j) {d["z"]} {d["K"]}\n    {d["aN"]}\n    '
        f'{1444 * d["aN"] + d["bN"]}\n    {d["gN"]})\n'
        f'    evenMassFactor evenMassWeights ({d["p"]} + 2 * {d["z"]}) 0 = true := by\n'
        '  decide +kernel\n\n' + f'end {NS}\n')
    (DIR / 'CaptureCheck.lean').write_text(
        HDR + f'public import {P}.FiniteRank.EvenMass.MapData\n'
        f'public import CAS.Numerics.MapNormChecks\n\n'
        '/-!\n# The capture check of the even fields\n\n'
        'The `LDLᵀ` check `evenCapture_ldlt` certifies that `Z Zᵀ`, scaled by the capture eigenvalues,\n'
        'dominates the center of the ball Gram matrix of the capture vectors plus `19 · 2^-14 I`\n'
        '(kernel reduction).\n-/\n\n'
        '@[expose] public section\n\n' + f'namespace {NS}\n\n'
        'open CAS.Numerics\n\n'
        'set_option maxRecDepth 100000 in\n'
        + theorem_doc(
            'The stored LDLᵀ data certify the capture-map residual matrix with the '
            '`19 * 2^(-14)` margin for the ball Gram center.') +
        'theorem evenCapture_ldlt : ldltCheck (captureMapMatrix (fun j k ↦ evenMapZ j k) evenMapLam\n'
        f'    evenGramCenter {d["z"]} {d["e"]} {d["t"]} {d["h"]}) evenCaptureFactor evenCaptureWeights\n'
        f'    (2 * {d["e"]} + 2 * {d["z"]}) 0 = true := by\n'
        '  decide +kernel\n\n' + f'end {NS}\n')

def design():
    import numpy as np
    import mpmath as mp
    mp.mp.dps = 120
    n = 19
    sums = range_sums()
    S = [[sum(sums[t][19 * i + j] for t in range(76)) for j in range(n)] for i in range(n)]
    # constants
    eta = Fr(1, 4096); piq = Fr(3141593, 10 ** 6)
    Wsum = 2246954853215722011966704
    Omega = piq / 606 * Wsum / 2 ** 65
    C = Fr(1945122047616800, 2 ** 36); T = [1, 192, 192, 45150, 1, 299, 299]
    def err(k):
        t = T[2 * k]
        return C * (Fr(t, 2 ** 62) + (1 + Fr(1, 2 ** 62)) * Fr(361200 * 151, 2 ** 65)) + Fr(150 * (t + 1), 2 ** 37)
    Delta = sum(err(k) ** 2 for k in range(3))
    DELTA = Fr(math.ceil(Delta * 10 ** 20), 10 ** 20)
    Delta = DELTA
    massA = (1 + eta) * piq * Fr(2 ** 256, 606 * 2 ** 330)
    massB = (1 + 1 / eta) * 19 * Omega * Delta
    print('Omega', float(Omega), 'Delta', float(Delta), 'massA', float(massA), 'massB', float(massB),
          'massB*22^3', float(massB) * 22 ** 3)
    p = 128
    aN = math.ceil(massA * 2 ** p); bN = math.ceil(massB * 2 ** p); gam2 = Fr(447, 100) ** 2
    gN = math.floor(gam2 * 2 ** p)
    K = 22 ** 3
    # frozen Gram (float) and G_e
    Sf = np.array(S, dtype=float)
    Gphi = K * float(aN) / 2 ** p * Sf + K * float(1444 * aN + bN) / 2 ** p * np.eye(n)
    lam_num = [int(x) for x in json.load(open(HW / 'Ball/Data/Eigenvectors/grid.json'))['eig_val_even']]
    lam_bar = np.array(lam_num, dtype=float) / 2.0 ** 96
    npy = np.load(HW / 'Computation/BallEigenpairs/closure/results/G_q_even.npy')
    Hf = np.diag(lam_bar) @ npy @ np.diag(lam_bar)
    t_bits = 60
    Hc = [[int(round(Hf[i, j] * 2 ** t_bits)) for j in range(n)] for i in range(n)]
    Hc = [[(Hc[i][j] + Hc[j][i]) // 2 if i <= j else 0 for j in range(n)] for i in range(n)]
    for i in range(n):
        for j in range(i): Hc[i][j] = Hc[j][i]
    h_bits = 14
    e_bits = 108
    lam = [4095 * x for x in lam_num]          # lam_i / 2^108 = (1 - 2^-12) num_i / 2^96
    lamt = np.array(lam, dtype=float) / 2.0 ** e_bits
    Gc = np.diag(1 / lamt) @ (np.array(Hc, dtype=float) / 2.0 ** t_bits) @ np.diag(1 / lamt)
    slack = 19 * 2.0 ** -h_bits / lamt.min() ** 2
    delta = 1.3 * slack
    w, V = np.linalg.eigh(Gc + delta * np.eye(n))
    Zf = V @ np.diag(np.sqrt(w)) @ V.T
    z = 40
    Zi = [[int(round(Zf[i, j] * 2 ** z)) for j in range(n)] for i in range(n)]
    Zr = np.array(Zi, dtype=float) / 2.0 ** z
    mapn = math.sqrt(np.linalg.eigvalsh(Zr.T @ Gphi @ Zr)[-1])
    print('delta', delta, 'map bound', mapn, 'target', 4.47, 'margin', 1 - mapn / 4.47)
    B = np.diag(lamt) @ Zr @ Zr.T @ np.diag(lamt) - np.array(Hc, dtype=float) / 2.0 ** t_bits - 19 * 2.0 ** -h_bits * np.eye(n)
    print('capture check min eig', np.linalg.eigvalsh(B)[0])
    A = float(gN) / 2 ** p * np.eye(n) - Zr.T @ Gphi @ Zr
    print('mass check min eig', np.linalg.eigvalsh(A)[0])
    json.dump(dict(DELTA_num=DELTA.numerator, DELTA_den=DELTA.denominator, S=S, Hc=Hc, Zi=Zi, lam=lam, aN=aN, bN=bN, gN=gN, p=p, z=z, t=t_bits, h=h_bits, e=e_bits,
                   K=K, Wsum=Wsum), open(SCR / 'even-mass-design.json', 'w'))
    # ---- exact integer matrices and LDL factors
    def mass_matrix():
        M = [[0] * n for _ in range(n)]
        T = [[sum(S[k][l] * Zi[l][j] for l in range(n)) for j in range(n)] for k in range(n)]
        for i in range(n):
            for j in range(n):
                M[i][j] = (gN * 2 ** (2 * z) if i == j else 0) - K * (
                    aN * sum(Zi[k][i] * T[k][j] for k in range(n)) + (1444 * aN + bN) * sum(Zi[k][i] * Zi[k][j] for k in range(n)))
        return M, p + 2 * z
    def capture_matrix():
        s = 2 * e_bits + 2 * z
        M = [[lam[i] * lam[j] * sum(Zi[i][k] * Zi[j][k] for k in range(n)) - Hc[i][j] * 2 ** (s - t_bits)
              - (n * 2 ** (s - h_bits) if i == j else 0) for j in range(n)] for i in range(n)]
        return M, s
    def ldl_factor(M, s, sigma_rel=1e-12):
        A = mp.matrix(n, n)
        for i in range(n):
            for j in range(n):
                A[i, j] = mp.mpf(M[i][j]) / mp.mpf(2) ** s
        ev = min(mp.eigsy(A)[0])
        sigma = ev * mp.mpf(sigma_rel) if ev > 0 else None
        assert sigma is not None, ('not positive', ev)
        A2 = A - sigma * mp.eye(n)
        L = mp.eye(n); D = [mp.mpf(0)] * n
        for j in range(n):
            D[j] = A2[j, j] - sum(L[j, k] ** 2 * D[k] for k in range(j))
            for i in range(j + 1, n):
                L[i, j] = (A2[i, j] - sum(L[i, k] * L[j, k] * D[k] for k in range(j))) / D[j]
        Li = [[int(mp.nint(L[i, j] * mp.mpf(2) ** s)) for j in range(n)] for i in range(n)]
        di = [int(mp.nint(D[j] * mp.mpf(2) ** s)) for j in range(n)]
        assert min(di) >= 0
        return Li, di, float(ev)
    def ldlt_ok(M, Li, di, s):
        R = [[2 ** (2 * s) * M[i][j] - sum(Li[i][k] * di[k] * Li[j][k] for k in range(n)) for j in range(n)]
             for i in range(n)]
        return all(sum(abs(R[i][j]) + abs(R[j][i]) for j in range(n) if j != i) <= 2 * R[i][i] for i in range(n))
    Mm, sm = mass_matrix(); Lm, dm, evm = ldl_factor(Mm, sm)
    Mc, sc = capture_matrix(); Lc, dc, evc = ldl_factor(Mc, sc)
    print('mass ldl ok', ldlt_ok(Mm, Lm, dm, sm), 'min eig', evm, '| capture ldl ok', ldlt_ok(Mc, Lc, dc, sc), 'min eig', evc)
    d = json.load(open(SCR / 'even-mass-design.json'))
    d.update(Lm=Lm, dm=dm, Lc=Lc, dc=dc)
    json.dump(d, open(SCR / 'even-mass-design.json', 'w'))


FINAL_BODY = r'''/-!
# The mass map-norm bound of the even fields

The `{NR}` row checks, the column checks of the integer Gram matrices `massHatPlus` and the field
rows give the mass of every combination of the stored even fields by the stored Gram matrix
`evenMassGram` (`integral_norm_sq_sum_smul_storedEvenField_le`), hence of the fields
`frozenEvenFields` (`integral_norm_sq_sum_smul_frozenEvenFields_le`). With the matrix
`Z = evenMapZ / 2^40` and the two `LDLᵀ` checks, the coordinate-map bound gives the field `hmap`
of the correction for the frozen even fields, given an enclosure of the ball Gram matrix of the
capture vectors within `2^-14` of the center `evenGramCenter / 2^60`
(`norm_massCLM_frozenEvenFields_le`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenMass

open MeasureTheory Finset PDE.Analysis CAS.Numerics
  NavierStokes.Nonuniqueness.FiniteRank
open SobolevSpace SobolevSpace.GraphSpace
open NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.Ball
open scoped RealInnerProductSpace

local notation "M" => PiLp 2 (fun _ : Fin 3 ↦ DerivLp 3 2 Set.univ)

/-- Each of the 76 weighted Gram batches is within `2^256` of `2^256` times its stored
signed 128-bit entries, for all 19 by 19 field pairs. Batch `t` starts at row `1 + 4 * t`;
the first 75 batches have four rows and the final batch has rows 301 through 303. -/
theorem massRows_check {t : ℕ} (ht : t < 76) :
    massPartialCheck trigTableLiteral606 evenRad evenPol evenSw massCol (1 + 4 * t)
      (massRangeCount t) 256 (fun n ↦ signedSlot 128 n (massRowSums t)) = true := by
  interval_cases t
  exacts [{ROWCHECKS}]

/-- All 150 stored columns in each of the three components equal the packed columns of the
integer majorant Gram matrix `massHat`. -/
theorem massCol_eq {k : ℕ} (hk : k < 3) {l' : ℕ} (hl' : l' < 150) :
    massCol k l' = massHatColumn k l' := by
  interval_cases k
  · exact slot_eq_massHatColumn_of_chunksCheck massChunks0_check0 massChunks0_check1 hl'
  · exact slot_eq_massHatColumn_of_chunksCheck massChunks1_check0 massChunks1_check1 hl'
  · refine slot_eq_massHatColumn_of_chunkChecks (fun q hq ↦ ?_) hl'
    interval_cases q
    exacts [{COL2CHECKS}]

/-- The row-weighted integer Gram matrix of the stored even fields over the rows `1 ≤ a ≤ 303`. -/
def evenMassRowSum (i j : ℕ) : ℤ :=
  ∑ a ∈ range 303, (massRowWeight trigTableLiteral606 (a + 1) : ℤ) *
    massRowGram trigTableLiteral606 (a + 1) evenRad evenPol evenSw massCol i j

/-- Summing the 76 batch errors bounds each entry of the weighted Gram matrix within
`76 * 2^256` of `2^256` times the stored matrix `evenMassGram`. -/
theorem abs_evenMassRowSum_sub_le {i j : ℕ} (hi : i < 19) (hj : j < 19) :
    |evenMassRowSum i j - 2 ^ 256 * evenMassGram i j| ≤ 76 * 2 ^ 256 := by
  have h := sum_range_303_eq_ranges (fun a ↦ (massRowWeight trigTableLiteral606 a : ℤ) *
    massRowGram trigTableLiteral606 a evenRad evenPol evenSw massCol i j)
  rw [evenMassRowSum, h, evenMassGram, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ _t ∈ range 76, (2 : ℤ) ^ 256 := sum_le_sum fun t ht ↦ by
          rw [← massPartial_eq_sum]
          exact abs_massPartial_sub_le (massRows_check (mem_range.mp ht)) hi hj
    _ = 76 * 2 ^ 256 := by simp

/-- The row-weighted form of a combination. -/
theorem sum_massOmega_mul_form_eq (c : Fin 19 → ℝ) :
    ∑ a : Fin 304, massOmega trigTableLiteral606 a / 2 ^ 265 * ∑ i, ∑ j, c i * c j *
        (massRowGram trigTableLiteral606 a evenRad evenPol evenSw massCol i j : ℝ) =
      Real.pi / (606 * 2 ^ 330) * ∑ i, ∑ j, c i * c j * (evenMassRowSum i j : ℝ) := by
  rw [sum_massOmega_div_mul_eq trigTableLiteral606 (fun a ↦ ∑ i, ∑ j, c i * c j *
    (massRowGram trigTableLiteral606 a evenRad evenPol evenSw massCol i j : ℝ))]
  congr 1
  simp only [evenMassRowSum, Finset.mul_sum]
  push_cast
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  exact sum_congr rfl fun j _ ↦ sum_congr rfl fun a _ ↦ by ring

/-- The weighted Gram matrix of the 19 stored even fields has a nonnegative quadratic form. -/
theorem evenMassRowSum_form_nonneg (c : Fin 19 → ℝ) :
    0 ≤ ∑ i, ∑ j, c i * c j * (evenMassRowSum i j : ℝ) := by
  have h := sum_massOmega_mul_form_eq c
  have hpos : 0 < Real.pi / (606 * 2 ^ 330) := by positivity
  have hnn : 0 ≤ ∑ a : Fin 304, massOmega trigTableLiteral606 a / 2 ^ 265 * ∑ i, ∑ j, c i * c j *
      (massRowGram trigTableLiteral606 a evenRad evenPol evenSw massCol i j : ℝ) :=
    sum_nonneg fun a _ ↦ mul_nonneg (div_nonneg (massOmega_nonneg _ a) (by positivity))
      (massRowGram_form_nonneg massConvBound_check (fun k hk l' hl' ↦ massCol_eq hk hl') a c)
  rw [h] at hnn
  exact (mul_nonneg_iff_of_pos_left hpos).mp hnn

/-- The stored Gram form bounds the weighted Gram form after scaling by `2^256`, with a
squared coefficient-norm error of `1444 = 19 * 76` from the entrywise batch errors. -/
theorem evenMassRowSum_form_le (c : Fin 19 → ℝ) :
    ∑ i, ∑ j, c i * c j * (evenMassRowSum i j : ℝ) ≤
      2 ^ 256 * (∑ i : Fin 19, ∑ j : Fin 19, (evenMassGram i j : ℝ) * c i * c j +
        1444 * ∑ j, c j ^ 2) := by
  have h := sum_sum_mul_mul_le_of_abs_sub_le (A := fun i j : Fin 19 ↦ (evenMassRowSum i j : ℝ))
    (B := fun i j : Fin 19 ↦ 2 ^ 256 * (evenMassGram i j : ℝ)) (e := 76 * 2 ^ 256)
    (by positivity) (fun i j ↦ by
      have := abs_evenMassRowSum_sub_le i.isLt j.isLt
      exact_mod_cast this) c
  have e : ∑ i : Fin 19, ∑ j : Fin 19, c i * c j * (2 ^ 256 * (evenMassGram i j : ℝ)) =
      2 ^ 256 * ∑ i : Fin 19, ∑ j : Fin 19, (evenMassGram i j : ℝ) * c i * c j := by
    rw [Finset.mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact sum_congr rfl fun j _ ↦ by ring
  refine h.trans (le_of_eq ?_)
  rw [e]
  push_cast
  ring

set_option exponentiation.threshold 400 in
/-- The 304 quadrature weights sum to `π / (606 * 2^65)` times the certified integer
row-weight total. -/
theorem sum_massOmega_eq :
    ∑ a : Fin 304, massOmega trigTableLiteral606 a =
      Real.pi / (606 * 2 ^ 65) * {WSUM} := by
  have h := sum_massOmega_div_mul_eq trigTableLiteral606 (fun _ ↦ (2 : ℝ) ^ 265)
  have hw := massRowWeight_sum
  rw [natSum_eq_sum] at hw
  have hw' : ∑ a ∈ range 303, (massRowWeight trigTableLiteral606 (a + 1) : ℝ) =
      {WSUM} := by
    exact_mod_cast hw
  simp only [div_mul_cancel₀ _ (by positivity : (2 : ℝ) ^ 265 ≠ 0)] at h
  rw [h, ← Finset.sum_mul, hw']
  ring

set_option exponentiation.threshold 400 in
/-- **The mass of a combination of the stored even fields.** -/
theorem integral_norm_sq_sum_smul_storedEvenField_le (c : Fin 19 → ℝ) :
    ∫ x, ‖∑ j, c j • (storedEvenField j).cartesianVelocity x‖ ^ 2 ≤
      4 * Real.pi * 22 ^ 3 * (({AN} : ℝ) / 2 ^ 128 *
        (∑ i : Fin 19, ∑ j : Fin 19, (evenMassGram i j : ℝ) * c i * c j + 1444 * ∑ j, c j ^ 2) +
          ({BN} : ℝ) / 2 ^ 128 * ∑ j, c j ^ 2) := by
  have hcb := fun k hk ↦ NavierStokes.SpectralProfile.centralBinomLiteral_check ⟨k, hk⟩
  have h := integral_norm_sq_sum_smul_le_massRowGram (F := storedEvenField) storedEvenField_scale
    (fun j ↦ fieldRows j) hcb (T := fun κ ↦ (angularT κ : ℝ)) evenAngularRowsSound.part_le
    (fun κ ↦ Nat.cast_nonneg _) wordsSound_trigTableLiteral606 (by norm_num)
    (C := (coeffBound : ℝ) / 2 ^ 36)
    (fun j arr βk ↦ fieldCoeffSum_le_of_check (fieldRows j) (coeffSum j) arr βk)
    massConvBound_check (Mcol := massCol) (fun k hk l' hl' ↦ massCol_eq hk hl')
    (η := 1 / 4096) (by norm_num) c
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [sum_massOmega_mul_form_eq, sum_massOmega_eq]
  set X := ∑ i, ∑ j, c i * c j * (evenMassRowSum i j : ℝ)
  set Y := ∑ i : Fin 19, ∑ j : Fin 19, (evenMassGram i j : ℝ) * c i * c j + 1444 * ∑ j, c j ^ 2
  set N := ∑ j, c j ^ 2
  have hX0 : 0 ≤ X := evenMassRowSum_form_nonneg c
  have hXY : X ≤ 2 ^ 256 * Y := evenMassRowSum_form_le c
  have hN : 0 ≤ N := sum_nonneg fun j _ ↦ sq_nonneg _
  have hY : 0 ≤ Y := by
    have : (0 : ℝ) ≤ 2 ^ 256 * Y := hX0.trans hXY
    exact (mul_nonneg_iff_of_pos_left (by positivity)).mp this
  have hπ := Real.pi_lt_d6
  have hπ0 := Real.pi_pos
  have hΔ : ∑ k : Fin 3, massNodeError ((coeffBound : ℝ) / 2 ^ 36) (fun κ ↦ (angularT κ : ℝ)) k ^ 2
      ≤ {DELTA} := by
    simp only [Fin.sum_univ_three, massNodeError, angularT, coeffBound]
    norm_num
  have h1 : (1 + 1 / 4096) * (Real.pi / (606 * 2 ^ 330) * X) ≤
      ({AN} : ℝ) / 2 ^ 128 * Y := by
    calc (1 + 1 / 4096) * (Real.pi / (606 * 2 ^ 330) * X)
        ≤ (1 + 1 / 4096) * (3.141593 / (606 * 2 ^ 330) * (2 ^ 256 * Y)) := by gcongr
      _ = ((1 + 1 / 4096) * (3.141593 / (606 * 2 ^ 330)) * 2 ^ 256) * Y := by ring
      _ ≤ ({AN} : ℝ) / 2 ^ 128 * Y := mul_le_mul_of_nonneg_right (by norm_num) hY
  have h2 : (1 + 1 / (1 / 4096)) * (Real.pi / (606 * 2 ^ 65) * {WSUM} *
      (19 * ∑ k : Fin 3, massNodeError ((coeffBound : ℝ) / 2 ^ 36)
        (fun κ ↦ (angularT κ : ℝ)) k ^ 2)) * N ≤
      ({BN} : ℝ) / 2 ^ 128 * N := by
    refine mul_le_mul_of_nonneg_right ?_ hN
    have hΔ0 : 0 ≤ ∑ k : Fin 3, massNodeError ((coeffBound : ℝ) / 2 ^ 36)
        (fun κ ↦ (angularT κ : ℝ)) k ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
    calc _ ≤ (1 + 1 / (1 / 4096)) * (3.141593 / (606 * 2 ^ 65) * {WSUM} *
          (19 * ({DELTA}))) := by
          gcongr
      _ ≤ _ := by norm_num
  linarith

set_option exponentiation.threshold 400 in
/-- **The mass of a combination of the frozen even fields.** -/
theorem integral_norm_sq_sum_smul_frozenEvenFields_le (c : Fin 19 → ℝ) :
    ∫ x, ‖∑ j, c j • (frozenEvenFields j).cartesianVelocity x‖ ^ 2 ≤
      22 ^ 3 * (({AN} : ℝ) / 2 ^ 128 *
        (∑ i : Fin 19, ∑ j : Fin 19, (evenMassGram i j : ℝ) * c i * c j + 1444 * ∑ j, c j ^ 2) +
          ({BN} : ℝ) / 2 ^ 128 * ∑ j, c j ^ 2) := by
  have hx : ∀ x, ‖∑ j, c j • (frozenEvenFields j).cartesianVelocity x‖ ^ 2 =
      eigenvectorNormalization ^ 2 * ‖∑ j, c j • (storedEvenField j).cartesianVelocity x‖ ^ 2 := by
    intro x
    simp only [cartesianVelocity_frozenEvenFields, Pi.smul_apply, smul_comm (c _),
      ← Finset.smul_sum, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, neg_sq]
  simp only [hx]
  rw [integral_const_mul, eigenvectorNormalization_sq]
  have h := integral_norm_sq_sum_smul_storedEvenField_le c
  have hπ := Real.pi_pos
  calc (4 * Real.pi)⁻¹ * ∫ x, ‖∑ j, c j • (storedEvenField j).cartesianVelocity x‖ ^ 2
      ≤ (4 * Real.pi)⁻¹ * (4 * Real.pi * 22 ^ 3 * (({AN} : ℝ) / 2 ^ 128 *
        (∑ i : Fin 19, ∑ j : Fin 19, (evenMassGram i j : ℝ) * c i * c j + 1444 * ∑ j, c j ^ 2) +
          ({BN} : ℝ) / 2 ^ 128 * ∑ j, c j ^ 2)) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by field_simp

/-- The capture eigenvalues are `evenMapLam / 2^108`. -/
theorem evenCaptureEigenvalue_eq_evenMapLam (j : Fin 19) :
    evenCaptureEigenvalue j = (evenMapLam j : ℝ) / 2 ^ 108 := by
  rw [evenCaptureEigenvalue_eq, evenEigenvalues, evenMapLam,
    FloatLib.Numerics.Interval.BinaryGrid.cast_toRat, FloatLib.Numerics.Interval.BinaryGrid.value,
    captureDeflation]
  have hs : ((FloatLib.Numerics.Interval.BinaryGrid.scale 96 : ℤ) : ℝ) = 2 ^ 96 := by
    simp [FloatLib.Numerics.Interval.BinaryGrid.scale, Int.shiftLeft_eq]
    norm_num
  rw [hs]
  push_cast
  ring

/-- Every stored capture-eigenvalue numerator `evenMapLam j` is nonzero. -/
theorem evenMapLam_ne_zero (j : Fin 19) : evenMapLam j ≠ 0 := by
  have h := evenCaptureEigenvalue_pos j
  rw [evenCaptureEigenvalue_eq_evenMapLam] at h
  intro h0
  rw [h0, Int.cast_zero, zero_div] at h
  exact lt_irrefl 0 h

/-- The capture vectors are dominated by the coordinate map `Z = evenMapZ / 2^40`, given an
enclosure of their ball Gram matrix within `2^-14` of the center `evenGramCenter / 2^60`. -/
theorem evenCapture_form_le
    (hH : ∀ i j, |evenCaptureGramIntegral i j - (evenGramCenter i j : ℝ) / 2 ^ 60| ≤ 1 / 2 ^ 14)
    (a : Fin 19 → ℝ) :
    ∑ i, ∑ j, evenCaptureGramIntegral i j / (evenCaptureEigenvalue i * evenCaptureEigenvalue j) *
      a i * a j ≤ ∑ k, (∑ j, (evenMapZ j k : ℝ) / 2 ^ 40 * a j) ^ 2 := by
  have h := form_le_of_ldltCheck_captureMapMatrix (Zi := fun j k ↦ evenMapZ j k)
    (lam := evenMapLam) (Hc := evenGramCenter) (z := 40) (e := 108) (t := 60) (h := 14)
    (by norm_num) (by norm_num) evenCapture_ldlt (H := evenCaptureGramIntegral) hH
    evenMapLam_ne_zero a
  simp only [evenCaptureEigenvalue_eq_evenMapLam]
  exact h

/-- **The field `hmap` for the frozen even fields**, given an enclosure of the ball Gram matrix
of the capture vectors within `2^-14` of the center `evenGramCenter / 2^60`. -/
theorem norm_massCLM_frozenEvenFields_le
    (hH : ∀ i j, |evenCaptureGramIntegral i j - (evenGramCenter i j : ℝ) / 2 ^ 60| ≤ 1 / 2 ^ 14)
    (g : M) :
    ‖Stationary.massCLM (∑ j, ⟪evenCaptureCoordinates j, g⟫ •
      (frozenEvenFields j).velocityH1 (frozenEvenFields_scale_pos j))‖ ≤
        (Frozen.mapNorm : ℝ) * ‖g‖ := by
  have hγ : (Frozen.mapNorm : ℝ) = 447 / 100 := by norm_num [Frozen.mapNorm]
  rw [hγ]
  refine norm_massCLM_sum_inner_smul_le frozenEvenFields frozenEvenFields_scale_pos
    (fun j k ↦ (evenMapZ j k : ℝ) / 2 ^ 40) (by norm_num) (fun a ↦ ?_) (fun y ↦ ?_) g
  · exact evenCapture_form_le hH a
  · have h := integral_norm_sq_sum_smul_frozenEvenFields_le (fun j ↦ ∑ k,
      (evenMapZ j k : ℝ) / 2 ^ 40 * y k)
    have hc := form_le_of_ldltCheck_massMapMatrix evenMass_ldlt y
    have hg : ({GN} : ℝ) / 2 ^ 128 ≤
        (447 / 100) ^ 2 := by norm_num
    have hy : 0 ≤ ∑ k, y k ^ 2 := sum_nonneg fun k _ ↦ sq_nonneg _
    refine h.trans (le_trans (le_of_eq ?_) (hc.trans (mul_le_mul_of_nonneg_right hg hy)))
    push_cast
    ring

end NavierStokes.Nonuniqueness.FiniteRank.EvenMass
'''


def final_proof():
    d = json.load(open(SCR / 'even-mass-design.json'))
    nr = len(RANGES)
    imps = (f'public import {P}.FiniteRank.EvenMass.MapChecks\n'
            f'public import {P}.FiniteRank.EvenMass.CaptureCheck\n' +
            ''.join(f'public import {P}.FiniteRank.EvenMass.ColumnChecks{c}{h}\n'
                    for c in range(2) for h in range(2)) +
            ''.join(f'public import {P}.FiniteRank.EvenMass.ColumnChecks2_{q:02d}\n'
                    for q in range(NCH)) +
            f'public import {P}.FiniteRank.EvenMass.ConvBound\n'
            f'public import {P}.FiniteRank.MapNorms\n'
            f'public import {P}.FiniteRank.EvenInteraction.Fields\n'
            f'public import {P}.FiniteRank.FrozenEvenFields\n\n')
    checks = wrap_list([f'massRows{t:02d}_check' for t in range(nr)], indent='    ')
    checks = checks.strip()[1:-1]
    delta = f'({d["DELTA_num"]} : ℝ) / {d["DELTA_den"]}'
    col2 = wrap_list([f'massChunk2_{q}_check' for q in range(NCH)], indent='      ').strip()[1:-1]
    body = (FINAL_BODY.replace('{NR}', str(nr)).replace('{ROWCHECKS}', checks)
            .replace('{COL2CHECKS}', col2)
            .replace('{AN}', str(d['aN'])).replace('{BN}', str(d['bN'])).replace('{GN}', str(d['gN']))
            .replace('{WSUM}', str(d['Wsum'])).replace('{DELTA}', delta))
    (DIR / 'Final.lean').write_text(HDR + imps + body)


if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('stages', nargs='+', choices=['columns', 'rows', 'design', 'final'])
    ap.add_argument('--probe-dir', required=True)
    args = ap.parse_args()
    SCR = Path(args.probe_dir)
    DIR.mkdir(parents=True, exist_ok=True)
    for stage in args.stages:
        if stage == 'final':
            final()
            final_proof()
        else:
            globals()[stage]()
