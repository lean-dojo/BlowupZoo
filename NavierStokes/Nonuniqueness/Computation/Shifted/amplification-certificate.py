#!/usr/bin/env python3
"""The amplification certificate of the frozen fields of a shifted family.

The adaptation of `../Determinant/amplification-certificate.py` to a family TAG (Lower or Upper).
Inputs: Data/<TAG>/energy-center.json (the energy Gram centers of the frozen fields of the family
with the weights 4 kappa_j, at 2^-30, enclosure radius 7264: `frozenEnergy_enclosure`, written by
`energy-modules.py`) and ../Determinant/Data/amplification-certificate.json (the dual Gram
midpoints Q of the route at 2^-30 with their radius eQ, `Eigenvalue.ampQ`, `Eigenvalue.ampEQ`;
the dual fields do not depend on the family).

Output (with --write): Data/<TAG>/amplification-certificate.json with
  BAt, Lt, dt, gnum, gamma   the sandwich certificate `g B - B A B >= 0` of the determinant
             generator (`../Determinant/determinant-certificates.py`) for B = E + 25 eE 1,
             A = Q + 25 eQ 1, g a factor 1.0001 above the largest eigenvalue of A^1/2 B A^1/2,
and the Lean module Eigenvalue/Shifted/<TAG>/Amplification.lean, whose bound is the integer
t >= 1 + sqrt(g / c), c = 0.493. Without --write the script recomputes the data and compares them
with the files on disk.

  python3 amplification-certificate.py --tag Lower --write
"""
import argparse, importlib.util, json, math, sys, textwrap
from fractions import Fraction as Fr
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
spec = importlib.util.spec_from_file_location('dc', HERE.parent / 'Determinant' /
                                              'determinant-certificates.py')
dc = importlib.util.module_from_spec(spec)
spec.loader.exec_module(dc)

M = 25
S = 30
GAMMA = 30
RADIUS = 7264
SAFETY = 1.0001
C = Fr(493, 1000)
HEADER = """/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module
"""


def pair_index(a, b):
    return 25 * a - a * (a - 1) // 2 + (b - a)


def certificate(tag):
    center = json.loads((HERE / 'Data' / tag / 'energy-center.json').read_text())['center']
    route = json.loads((ROOT / 'Computation/Determinant/Data/amplification-certificate.json')
                       .read_text())
    E = [[center[pair_index(min(a, b), max(a, b))] for b in range(M)] for a in range(M)]
    Q, eQ = route['Q'], route['eQ']
    eE = RADIUS * 2 ** S
    BE = dc.shift_diag(E, M * eE)
    AQ = dc.shift_diag(Q, M * eQ)
    Bf = dc.to_float([[Fr(v, 1 << S) for v in r] for r in BE])
    Af = dc.to_float([[Fr(v, 1 << S) for v in r] for r in AQ])
    wA, VA = np.linalg.eigh(Af)
    sA = VA @ np.diag(np.sqrt(np.clip(wA, 0, None))) @ VA.T
    gstar = float(np.linalg.eigvalsh(sA @ Bf @ sA)[-1])
    cert = dc.sandwich_certificate(BE, AQ, S, GAMMA, gstar * SAFETY)
    g = Fr(cert['gnum'], 2 ** GAMMA)
    t = math.isqrt(int(g / C)) + 2
    assert Fr(t - 1) ** 2 * C >= g and Fr(t - 2) ** 2 * C < g, "t is not the bound of 1 + sqrt(g/c)"
    return {'eE': eE, 'BAt': cert['BA'], 'Lt': cert['L'], 'dt': cert['d'], 'gnum': cert['gnum'],
            'gamma': GAMMA}, t, 1 + math.sqrt(g / C)


def wrap(text):
    """Fill a paragraph to lines of at most 100 characters, without breaking code spans."""
    import re
    keep = re.sub(r'`[^`]*`', lambda m: m.group(0).replace(' ', '\u00a0'), text)
    out = textwrap.fill(keep, 100, break_long_words=False, break_on_hyphens=False)
    return out.replace('\u00a0', ' ')


def lean_module(tag, data, t, t_exact):
    ns = f'NavierStokes.Nonuniqueness.Shifted.{tag}'
    path = f'"../../../Computation/Shifted/Data/{tag}/amplification-certificate.json"'
    doc = wrap(f'**`amplification`**: `‖h + Φ ℓ h‖ ≤ {t} ‖h‖` for the determinant fields of the '
               f'frozen fields of the {tag.lower()} endpoint with the weights `4 κ_j`, the '
               f'amplification hypothesis of `Eigenvalue.exists_unstable_eigen_mem_Ioo_of_fields`. '
               f'From the energy enclosure `frozenEnergy_enclosure` (radius `{RADIUS}`) and the '
               f'sandwich certificate `g B - B A B ⪰ 0` with `g = ampG / 2^30` (`amp_tG_check`, '
               f'checked by `cega [fast]`), `1 + √(g / c) = {t_exact:.2f} ≤ {t}`. The tables '
               f'`B A`, `L`, `d` of the certificate are read from '
               f'`Computation/Shifted/Data/{tag}/amplification-certificate.json`, written by '
               f'`Computation/Shifted/amplification-certificate.py`.')
    tables = []
    for key, name, typ, doc_rows, doc_val in (
            ('BAt', 'ampBA', 'm', 'The table `BA` of the certificate data.',
             'The product `B A` of the sandwich certificate.'),
            ('Lt', 'ampL', 'm', 'The table `L` of the certificate data.',
             'The `LDLᵀ` factor of the sandwich certificate.'),
            ('dt', 'ampD', 'v', 'The weights `d` of the certificate data.',
             'The diagonal of the `LDLᵀ` factor.')):
        if typ == 'm':
            tables.append(f"""/-- {doc_rows} -/
def {name}Rows : Array (Array Int) :=
  json_data%
    (include_str {path}) "{key}"

/-- {doc_val} -/
def {name} (i j : Fin 25) : ℤ := ({name}Rows.getD i.val #[]).getD j.val 0
""")
        else:
            tables.append(f"""/-- {doc_rows} -/
def {name}Row : Array Nat :=
  json_data%
    (include_str {path}) "{key}"

/-- {doc_val} -/
def {name} (i : Fin 25) : ℕ := {name}Row.getD i.val 0
""")
    tabs = '\n'.join(tables)
    return HEADER + f"""
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.{tag}.EnergyFrozen
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Amplification
public import CAS.Numerics.Json
public import CAS.Numerics.Tactic

/-!
# The amplification bound of the {tag.lower()} family

{doc}
-/

@[expose] public noncomputable section

open PDE.Analysis.Operator

namespace {ns}

open CAS.Numerics Determinant Eigenvalue

{tabs}
/-- The numerator at `2^-30` of the constant `g` of the sandwich certificate. -/
def ampG : ℤ := {data['gnum']}

/-- The amplification certificate. -/
theorem amp_tG_check : sandwichCheck (shiftDiagNumerator ampQ ((25 : ℕ) * ampEQ))
    (shiftDiagNumerator (centerMatrix energyCenterLit) ((25 : ℕ) * ({RADIUS} * 2 ^ 30))) ampBA ampL
      ampD ampG 30 30 30 0 = true := by
  cega [fast]

/-- **The amplification bound of the {tag.lower()} family.** -/
theorem amplification (h : oddTests.weighted Frozen.energyWeight) :
    ‖h + reconstruction (determinantField family.frozenField family.frozenField_scale_eq
      fun j ↦ 4 * oddDualWeight j) (oddCoordinates oddTests energyWeight_pos h)‖ ≤ {t} * ‖h‖ := by
  refine amplification_of_enclosure family frozenEnergy_enclosure (by norm_num [ampG])
    amp_tG_check ?_ h
  have hsq : √((ampG : ℝ) / 2 ^ 30 * (Frozen.energyWeight : ℝ)⁻¹) ≤ {t - 1} :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by simp only [ampG, Frozen.energyWeight]; norm_num⟩
  linarith

end {ns}
"""


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--tag', required=True, choices=['Lower', 'Upper'])
    ap.add_argument('--write', action='store_true')
    a = ap.parse_args()
    data, t, t_exact = certificate(a.tag)
    out = HERE / 'Data' / a.tag / 'amplification-certificate.json'
    lean = ROOT / 'Eigenvalue' / 'Shifted' / a.tag / 'Amplification.lean'
    text, module = json.dumps(data), lean_module(a.tag, data, t, t_exact)
    if a.write:
        out.write_text(text)
        lean.write_text(module)
        print('wrote', out, lean)
    else:
        same = (out.exists() and json.loads(out.read_text()) == json.loads(text) and
                lean.exists() and lean.read_text() == module)
        print('data on disk', 'agree' if same else 'DIFFER')
    g = data['gnum'] / 2 ** GAMMA
    print('g', g, 't_G', t_exact, 'bound', t)
    sys.exit(0 if a.write or same else 1)


if __name__ == '__main__':
    main()
