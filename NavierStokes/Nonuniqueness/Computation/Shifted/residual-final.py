#!/usr/bin/env python3
"""The final residual Gram enclosure of a shifted field family.

The adaptation of `../Determinant/residual-gram-final.py` to a shifted family TAG (Lower or
Upper). Steps:

  python3 residual-final.py --tag TAG --lean-export FILE.lean
      writes a Lean file whose `#eval`s print the values of the family that the parameters need
      (`gramCenter`, `defCenter`, `defAbsHi` of `TAG.residualGrams`, `resErrRow`, `resErrY` of
      `TAG.residualRowBudgets`);
  lake env lean FILE.lean > VALUES
  python3 residual-final.py --tag TAG --values VALUES --write
      writes Data/<TAG>/residual-inputs.json (the centers `gram_center` C_ab at 2^-80, the
      bound `radius` of 22^3 E_ab over the pairs and the bound `weighted_radius` = `resEpsA` of
      16 kHi_ab 22^3 E_ab over the pairs, the input of `residual-certificate.py`), the
      parameters `t`, `t'` of the Cauchy-Schwarz splits, the a priori bounds of the diagonal split
      forms and the entry errors (Data/<TAG>/residual-final.json, read by
      `Eigenvalue/Shifted/<TAG>/ResidualFinalData.lean`), chosen so
      that the rational checks `finalDiagCheck`, `finalPairCheck` hold (verified here in exact
      arithmetic with the formula of `residualGramErrQ`), and the bound `resEpsA` of the weighted
      radii `16 kHi_ab 22^3 E_ab` (`Eigenvalue/Shifted/<TAG>/ResidualCertificate.lean`).
Without --write the files on disk are compared with the generated text.
"""
import argparse, json, math, sys
from fractions import Fraction as F
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
SCRIPT = '`Computation/Shifted/residual-final.py`'
HEADER = """/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module
"""
SHIFT = {'Lower': '21/200', 'Upper': '3/25'}
RAD = DRAD = 2 ** 31
ETA_Q = F(2 * 10 ** 6) * F(613, 2 ** 41) / 612
PI_HI = F(314159265358979323847, 10 ** 20)
TS, GS = 2 ** 24, 2 ** 120


def fill(text):
    """A paragraph wrapped at 100 characters, without breaking code spans."""
    import re, textwrap
    keep = re.sub(r'`[^`]*`', lambda m: m.group(0).replace(' ', '\u00a0'), text)
    return textwrap.fill(keep, 100, break_long_words=False,
                         break_on_hyphens=False).replace('\u00a0', ' ')


def lean_export(tag):
    ns = f'NavierStokes.Nonuniqueness.Shifted.{tag}'
    return f"""import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.{tag}.ResidualGrams

open NavierStokes.Nonuniqueness.Shifted

/-- Print the values of a list of integers on one line. -/
def printRow (xs : List Int) : IO Unit := IO.println (" ".intercalate (xs.map toString))

#eval printRow ((List.range 25).flatMap fun b ↦ (List.range (b + 1)).map fun a ↦
  gramCenter {ns}.residualGrams a b)
#eval printRow ((List.range 25).map fun a ↦ defCenter {ns}.residualGrams a)
#eval printRow ((List.range 25).map fun a ↦ defAbsHi {ns}.residualGrams a)
#eval printRow ((List.range 75).map fun t ↦
  (resErrRow {ns}.residualRowBudgets (t / 3) (t % 3) : Int))
#eval printRow ((List.range 50).map fun t ↦
  (resErrY {ns}.residualRowBudgets (t / 2) (t % 2) : Int))
"""


def err_q(Ga, Gb, Ka, Kb, Da, Db, Pa, Pb, ex, ey, t, tp):
    S = PI_HI / 2 * (ex + F(101, 100) * ey) ** 2
    SY = PI_HI / 2 * ey ** 2
    dR = F(4, 10 ** 8)
    return (ETA_Q / 2 * (Ga + Gb)
            + (t * (3 * S) + (Kb - Db + 3 * S) / t + (tp * dR * 3 * SY + (Pb + dR * 3 * SY) / tp)) / 2
            + (t * (3 * S) + (Ka - Da + 3 * S) / t + (tp * dR * 3 * SY + (Pa + dR * 3 * SY) / tp)) / 2
            + 2 * (3 * S + dR * 3 * SY))


def parameters(cent, dc, dab, erow, ey_):
    idx = lambda a, b: b * (b + 1) // 2 + a
    KaQ = lambda a: F(cent[idx(a, a)] + RAD, 2 ** 80)
    DaQ = lambda a: F(dc[a] - DRAD, 2 ** 80)
    PaQ = lambda a: F(dab[a], 2 ** 80)
    row_max = lambda c: max(erow[3 * c], erow[3 * c + 1], erow[3 * c + 2])
    y_max = lambda c: max(ey_[2 * c], ey_[2 * c + 1])
    exQ = lambda a, b: F(max(row_max(a), row_max(b)), 2 ** 80)
    eyQ = lambda a, b: F(max(y_max(a), y_max(b)), 2 ** 80)

    def params(a, b):
        ex, ey = exQ(a, b), eyQ(a, b)
        S = float(PI_HI) / 2 * float(ex + F(101, 100) * ey) ** 2
        SY = float(PI_HI) / 2 * float(ey) ** 2
        Qa = float(KaQ(a) - DaQ(a)) + 3 * S
        Qb = float(KaQ(b) - DaQ(b)) + 3 * S
        t = math.sqrt((Qa + Qb) / 2 / (3 * S))
        tp = math.sqrt((float(PaQ(a)) + float(PaQ(b))) / 2 / (4e-8 * 3 * SY))
        return max(1, round(t * TS)), max(1, round(tp * TS))

    tL, tpL, eL, gL = [0] * 325, [0] * 325, [0] * 325, [0] * 25
    for a in range(25):
        tn, tpn = params(a, a)
        tL[idx(a, a)], tpL[idx(a, a)] = tn, tpn
        t, tp = F(tn, TS), F(tpn, TS)
        rhs = KaQ(a) + err_q(0, 0, KaQ(a), KaQ(a), DaQ(a), DaQ(a), PaQ(a), PaQ(a), exQ(a, a),
                             eyQ(a, a), t, tp)
        gL[a] = math.ceil(rhs / (1 - ETA_Q) * GS * (1 + F(1, 10 ** 9))) + 1
        assert rhs <= (1 - ETA_Q) * F(gL[a], GS)
    for b in range(25):
        for a in range(b + 1):
            if a != b:
                tL[idx(a, b)], tpL[idx(a, b)] = params(a, b)
            t, tp = F(tL[idx(a, b)], TS), F(tpL[idx(a, b)], TS)
            e = err_q(F(gL[a], GS), F(gL[b], GS), KaQ(a), KaQ(b), DaQ(a), DaQ(b), PaQ(a), PaQ(b),
                      exQ(a, b), eyQ(a, b), t, tp)
            eL[idx(a, b)] = math.ceil(e * GS * (1 + F(1, 10 ** 9))) + 1
            assert e <= F(eL[idx(a, b)], GS)
    return tL, tpL, gL, eL


def amp_hi():
    """The bounds `ampKHi a b = 2^80 / (sLo_a sLo_b)` of `κ_a κ_b` (`Eigenvalue.ampKHi`)."""
    amp = json.loads((HERE.parent / 'Determinant/Data/amplification-certificate.json').read_text())
    s_lo = amp['sLo']
    return [[F(2 ** 80, s_lo[a] * s_lo[b]) for b in range(25)] for a in range(25)]


def final_data(tag):
    ns = f'NavierStokes.Nonuniqueness.Shifted.{tag}'
    path = f'../../../Computation/Shifted/Data/{tag}/residual-final.json'
    defs = '\n\n'.join(
        f'/-- {doc} -/\ndef {name} : List ℕ :=\n  json_data% (include_str "{path}") "{key}"'
        for name, key, doc in [
            ('finalTLits', 't', 'The parameters `t` of the pairs at the scale `2^24`.'),
            ('finalTpLits', 'tp', "The parameters `t'` of the pairs at the scale `2^24`."),
            ('finalDiagLits', 'diag',
             'The a priori bounds of the diagonal split forms at the scale `2^120`.'),
            ('finalErrLits', 'err', 'The entry errors of the pairs at the scale `2^120`.')])
    doc = fill(f'For every pair `a ≤ b < 25` (slot `b(b+1)/2 + a`): the parameters `t`, `t\'` of the '
               f'Cauchy-Schwarz splits at the scale `2^24` (`finalTLits`, `finalTpLits`) and the '
               f'entry error (`finalErrLits`) at `2^120`; for every field the a priori bound of the '
               f'diagonal split form (`finalDiagLits`) at `2^120`. They are read from '
               f'`Computation/Shifted/Data/{tag}/residual-final.json`, written by {SCRIPT}; the '
               f'checks of `ResidualCertificate` decide whether they are valid.')
    return HEADER + f"""
public import Mathlib.Data.Nat.Basic
public import CAS.Numerics.Json

/-!
# The parameters of the final residual Gram enclosure of the {tag.lower()} family

{doc}
-/

@[expose] public section

namespace {ns}

{defs}

end {ns}
"""


def certificate_module(tag, eps_num, eps_bits, rmax):
    ns = f'NavierStokes.Nonuniqueness.Shifted.{tag}'
    pkg = f'NavierStokes.Nonuniqueness.Eigenvalue.Shifted.{tag}'
    lens = 'dataList_length'
    body = f"""/-- The rows of the subtracted table of the kernel are the rows `qRowAt` of `Q`. -/
theorem dataRow_table : ∀ k < 3, ∀ m < 301,
    residualCertificate.kernel.dataRow (4 + k) m = qRowAt k m := by
  intro k hk m hm
  have key : ∀ (l : List ℕ) (c : ℕ), l.length = 301 →
      listCheckFrom (qRowAt c) (fun _ ↦ true) 0 l.reverse = true →
        l.reverse.getD m 0 = qRowAt c m := fun l c hl hc ↦ by
      have h := (listCheckFrom_spec hc (k := m) (by rw [List.length_reverse, hl]; exact hm)).1
      rwa [Nat.zero_add] at h
  have hlen : ∀ k < 3, (dataLists (4 + k)).length = residualKernel.nrows (4 + k) := fun k hk ↦ by
    interval_cases k
    exacts [{lens}.2.2.2.2.1, {lens}.2.2.2.2.2.1, {lens}.2.2.2.2.2.2]
  rw [show residualCertificate.kernel = residualKernelOf dataLists dataSums from rfl,
    residualKernelOf_dataRow (hlen k hk)
      (by interval_cases k <;> exact hm)]
  interval_cases k
  · exact key _ 0 {lens}.2.2.2.2.1 dataList4_check
  · exact key _ 1 {lens}.2.2.2.2.2.1 dataList5_check
  · exact key _ 2 {lens}.2.2.2.2.2.2 dataList6_check

/-- The bound of the weighted radii of the Gram enclosure: `{eps_num} / 2^{eps_bits}`, above
`16 kHi_ab 22³ E_ab ≤ {float(rmax):.4e}` for every pair. -/
def resEpsA : ℚ := {eps_num} / 2 ^ {eps_bits}

/-- **The weighted radii** with the weights `4 κ_j` are at most `resEpsA`. -/
theorem res_hεA (a b : Fin 25) :
    |shiftedWeight a * shiftedWeight b| * Ball.eigenvectorNormalization ^ 2 *
      residualRadius residualCertificate (min a b) (max a b) ≤ (resEpsA : ℝ) :=
  weighted_residualRadius_le residualCertificate (by decide +kernel) a b"""
    imps = (f'public import {pkg}.ResidualFinalChecks\n'
            f'public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.ResidualTableGram\n'
            f'import Mathlib.Tactic.IntervalCases')
    doc = (f'The residual certificate of the shifted fields of the {tag.lower()} endpoint '
           f'(`μ = {SHIFT[tag]}`, `residualCertificate`, checked in `ResidualFinalChecks`) has the '
           f'rows `qRowAt` of `Q` as the rows of its subtracted table (`dataRow_table`), so that '
           f'`Shifted.abs_integral_inner_tableResidual_sub_le` encloses the Gram entries of the '
           f'residuals `tableResidual family qRowAt` within `residualRadius` of `residualCenter`, '
           f'and the weighted radii with the weights `4 κ_j` are at most `resEpsA` (`res_hεA`). '
           f'Written by {SCRIPT}.')
    import textwrap, re
    keep = re.sub(r'`[^`]*`', lambda m: m.group(0).replace(' ', ' '), doc)
    doc = textwrap.fill(keep, 100, break_long_words=False, break_on_hyphens=False).replace(' ', ' ')
    return HEADER + f"""
{imps}

/-!
# The residual Gram enclosure of the {tag.lower()} family

{doc}
-/

@[expose] public noncomputable section

namespace {ns}

open MeasureTheory CAS.Numerics
open Determinant (residualKernel oddTableField gramRad)
open scoped RealInnerProductSpace

{body}

end {ns}
"""



def checks_module(tag):
    ns = f'NavierStokes.Nonuniqueness.Shifted.{tag}'
    pkg = f'NavierStokes.Nonuniqueness.Eigenvalue.Shifted.{tag}'
    imps = (f'public import {pkg}.ResidualGrams\npublic import {pkg}.ResidualFinalData\n'
            f'public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.ResidualGramFinal')
    doc = fill(f'The Gram enclosures of the {tag.lower()} family with the final parameters '
               f'(`ResidualFinalData`) as a `Shifted.ResidualCertificate family`, and the kernel '
               f'checks of its diagonal bounds and entry errors (`residualCertificate_checked`). '
               f'Written by {SCRIPT}.')
    return HEADER + f"""
{imps}

/-!
# The final checks of the residual Gram enclosure of the {tag.lower()} family

{doc}
-/

@[expose] public noncomputable section

namespace {ns}

/-- **The residual certificate of the family.** -/
def residualCertificate : ResidualCertificate family :=
  {{ residualGrams with
    tLits := finalTLits
    tpLits := finalTpLits
    diagLits := finalDiagLits
    errLits := finalErrLits }}

/-- The final parameters pass their rational checks. -/
theorem residualCertificate_checked : residualCertificate.Checked :=
  ⟨by decide +kernel, by decide +kernel⟩

end {ns}
"""


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--tag', required=True, choices=['Lower', 'Upper'])
    ap.add_argument('--lean-export')
    ap.add_argument('--values')
    ap.add_argument('--write', action='store_true')
    a = ap.parse_args()
    if a.lean_export:
        Path(a.lean_export).write_text(lean_export(a.tag))
        return
    rows = [list(map(int, l.split())) for l in Path(a.values).read_text().split('\n') if l.strip()]
    cent, dc, dab, erow, ey_ = rows
    assert (len(cent), len(dc), len(dab), len(erow), len(ey_)) == (325, 25, 25, 75, 50)
    tL, tpL, gL, eL = parameters(cent, dc, dab, erow, ey_)
    idx = lambda a, b: b * (b + 1) // 2 + a
    E = lambda a, b: F(eL[idx(a, b)], GS) + F(RAD, 2 ** 80)
    k_hi = amp_hi()
    rmax = max(16 * k_hi[a][b] * 22 ** 3 * E(min(a, b), max(a, b))
               for a in range(25) for b in range(25))
    eps_bits = 60
    eps_num = math.ceil(rmax * 2 ** eps_bits)
    radius = max(22 ** 3 * E(a, b) for b in range(25) for a in range(b + 1))
    C = [[cent[idx(min(a, b), max(a, b))] for b in range(25)] for a in range(25)]
    weighted = F(eps_num, 2 ** eps_bits)
    inputs = {'gram_center': C, 'radius': f'{radius.numerator}/{radius.denominator}',
              'weighted_radius': f'{weighted.numerator}/{weighted.denominator}'}
    files = {
        HERE / 'Data' / a.tag / 'residual-inputs.json': json.dumps(inputs) + '\n',
        HERE / 'Data' / a.tag / 'residual-final.json':
            json.dumps({'t': [str(x) for x in tL], 'tp': [str(x) for x in tpL],
                        'diag': [str(x) for x in gL], 'err': [str(x) for x in eL]}) + '\n',
        ROOT / 'Eigenvalue' / 'Shifted' / a.tag / 'ResidualFinalData.lean': final_data(a.tag),
        ROOT / 'Eigenvalue' / 'Shifted' / a.tag / 'ResidualFinalChecks.lean': checks_module(a.tag),
        ROOT / 'Eigenvalue' / 'Shifted' / a.tag / 'ResidualCertificate.lean':
            certificate_module(a.tag, eps_num, eps_bits, rmax),
    }
    print('largest 22^3 E', float(radius), 'weighted radius bound', eps_num / 2 ** eps_bits)
    bad = 0
    for p, t in files.items():
        if a.write:
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_text(t)
        elif not p.exists() or p.read_text() != t:
            print('differs:', p.relative_to(ROOT))
            bad += 1
    sys.exit(1 if bad else 0)


if __name__ == '__main__':
    main()
