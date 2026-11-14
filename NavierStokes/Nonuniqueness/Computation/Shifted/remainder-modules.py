#!/usr/bin/env python3
"""Lean modules of the remainder check of the shifted tables.

The tables Q_a of a shifted family (`../Determinant/Data/residual-p-<tag>`, written by
`shifted-tables.py`) approximate P_a / 4 - mu W(B_a). The kernel bounds the remainder
Q - P / 4 + mu W row by row (`Shifted.remainderRowCheck`). This script writes
  Eigenvalue/Shifted/ConversionRows.lean   the conversion entries rounded at 2^64 as packed rows
                                           (shared by both families) and their check;
and for the family TAG (Lower or Upper), under Eigenvalue/Shifted/<TAG>/,
  QRows<k>Part<p>.lean                     the rows of the component k of Q at 2^37, read from the
                                           compact hex files, 80 rows per module;
  QRows.lean                               their lookup `qRowAt k m`;
  Remainder<k>Part<p>.lean                 the kernel checks of the rows of one range.

  python3 remainder-modules.py --write            (the conversion rows)
  python3 remainder-modules.py --tag Lower --write
Without --write the script compares the files on disk with the generated text.
"""
import argparse, importlib.util, sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
spec = importlib.util.spec_from_file_location('ek', HERE.parent / 'Determinant' /
                                              'energy-kernel-modules.py')
ek = importlib.util.module_from_spec(spec)
spec.loader.exec_module(ek)
wrap = None

HEADER = """/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module
"""
SCRIPT = '`Computation/Shifted/remainder-modules.py`'
GEN = 'NavierStokes.Nonuniqueness.Eigenvalue.Shifted'
# the shift n / d and the guard exponents of the radial and polar rows and of the swirl rows
FAMILIES = {'Lower': (21, 200, 75, 11), 'Upper': (3, 25, 72, 8)}
Q_PARTS = [0, 80, 160, 240, 301]
CHECK_PARTS = [0, 38, 76, 114, 152, 190, 228, 266, 301]


def fill(text):
    import re, textwrap
    keep = re.sub(r'`[^`]*`', lambda m: m.group(0).replace(' ', ' '), text)
    out = textwrap.fill(keep, 100, break_long_words=False, break_on_hyphens=False)
    return out.replace(' ', ' ')


def items(xs, indent='  '):
    """A Lean list literal over several lines of at most 100 characters."""
    lines, cur = [], indent + '['
    for i, x in enumerate(xs):
        piece = x + (', ' if i + 1 < len(xs) else ']')
        if len(cur) + len(piece.rstrip()) > 100:
            lines.append(cur.rstrip())
            cur = indent + '  '
        cur += piece
    lines.append(cur)
    return '\n'.join(lines)


def conversion_rows():
    rows = {c: items([f'nat_literal% (convRoundRow {c} {l})' for l in range(150)])
            for c in range(2)}
    doc = fill('The packed rows `convRoundRow c l`, `l < 150`, of the angular conversion '
               'rounded at `2^64` for the radial (`c = 0`) and polar (`c = 1`) components, '
               'computed during elaboration, with their sums. The kernel compares every stored '
               'row with its definition and checks that every entry is below `2^66` '
               '(`convRows_check`), and '
               'compares the stored sums with the sums of the rows (`convSum_check`). Written by '
               f'{SCRIPT}.')
    return HEADER + f"""
public import {GEN}.RemainderCheck
public import CAS.Numerics.NatLiteral
public import CAS.Numerics.Tactic
meta import {GEN}.RemainderCheck

/-!
# The stored rows of the rounded angular conversion

{doc}
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted

open CAS.Numerics

/-- The stored conversion rows of the radial component, from the first. -/
def convRows0 : List ℕ :=
{rows[0]}

/-- The stored conversion rows of the polar component, from the first. -/
def convRows1 : List ℕ :=
{rows[1]}

/-- The stored conversion rows of the component `k < 2`. -/
def convRowsAt (k : ℕ) : List ℕ := cond (Nat.beq k 0) convRows0 convRows1

/-- The stored sum of the conversion rows of the radial component. -/
def convSum0 : ℕ := nat_literal% (natSum 150 (convRoundRow 0))

/-- The stored sum of the conversion rows of the polar component. -/
def convSum1 : ℕ := nat_literal% (natSum 150 (convRoundRow 1))

/-- The stored sum of the conversion rows of the component `k < 2`. -/
def convSumAt (k : ℕ) : ℕ := cond (Nat.beq k 0) convSum0 convSum1

/-- Every stored row is its definition and has entries below `2^66`. -/
theorem convRows_check (c : Fin 2) (l : Fin 150) :
    (convRowsAt c).getD l 0 = convRoundRow c l ∧
      natAll 150 (fun j ↦ Nat.blt (convRound c l j) (Nat.pow 2 66)) = true := by
  revert c l
  cega [fast, batch := 10]

/-- The stored sums are the sums of the rows. -/
theorem convSum_check (c : Fin 2) :
    convSumAt c = listRowSum (convRowsAt c) ∧ (convRowsAt c).length = 150 := by
  revert c
  cega [fast, batch := 1]

end NavierStokes.Nonuniqueness.Shifted
"""


def q_rows(tag, k, p):
    lo, hi = Q_PARTS[p], Q_PARTS[p + 1]
    blocks = sorted({m // 10 for m in range(lo, hi)})
    bdefs = '\n\n'.join(
        f'/-- The rows `{10 * b}` to `{min(10 * b + 9, 300)}` of the component `{k}` of `Q`. -/\n'
        f'def qBlock{k}_{b} : Binary64WordTree {min(10, 301 - 10 * b)} :=\n'
        f'  hex_rows% 128 3750\n'
        f'    (include_str "../../../Computation/Determinant/Data/residual-p-{tag.lower()}/'
        f'c{k}-{b:02d}.hex")' for b in blocks)
    rdefs = '\n\n'.join(f'/-- Row `{m}` of the component `{k}` of `Q`. -/\n'
                        f'def qRow{k}_{m} : ℕ :=\n  nat_literal_priv% (qBlock{k}_{m // 10}.getNat '
                        f'{m % 10})' for m in range(lo, hi))
    doc = fill(f'The component `{k}` of the tables `Q` subtracted from the residuals of the '
               f'shifted fields of the {tag.lower()} endpoint: row `m` holds the coefficients of '
               f'the `β` mode `m`, slot `150 a + l` of 128 bits for the field `a` and the angular '
               f'index `l`, at `2^37`, read from the compact files '
               f'`Computation/Determinant/Data/residual-p-{tag.lower()}` (written by '
               f'`Computation/Shifted/shifted-tables.py`; any table is valid, the remainder check '
               f'bounds it). Written by {SCRIPT}.')
    return HEADER + f"""
public import CAS.Numerics.CompactRows
public import CAS.Numerics.NatLiteralPrivate
meta import CAS.Numerics.PackedSlots

/-!
# The table `Q` of the {tag.lower()} family, component {k}, rows {lo} to {hi - 1}

{doc}
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.{tag}

open CAS.Numerics

{bdefs}

{rdefs}

end NavierStokes.Nonuniqueness.Shifted.{tag}
"""


def q_lookup(tag):
    imports = '\n'.join(f'public import {GEN}.{tag}.QRows{k}Part{p}'
                        for k in range(3) for p in range(len(Q_PARTS) - 1))
    trees = '\n\n'.join(f'/-- Row `m` of the component `{k}` of `Q`. -/\n'
                        f'def qRow{k}At (m : ℕ) : ℕ :=\n'
                        f'{ek.lookup_tree(f"qRow{k}", "m", 301)}' for k in range(3))
    doc = fill(f'The lookup `qRowAt k m` of the 301 rows of each component of the tables `Q` of '
               f'the {tag.lower()} family (`QRows*`) by a balanced tree of comparisons. Written by '
               f'{SCRIPT}.')
    return HEADER + f"""
{imports}

/-!
# The table `Q` of the {tag.lower()} family

{doc}
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.{tag}

{trees}

/-- Row `m` of the component `k` of `Q`, the last component past `2`. -/
def qRowAt (k m : ℕ) : ℕ :=
  cond (Nat.beq k 0) (qRow0At m) (cond (Nat.beq k 1) (qRow1At m) (qRow2At m))

end NavierStokes.Nonuniqueness.Shifted.{tag}
"""


def remainder_cert(tag, k, p):
    n, d, g_mix, g_sw = FAMILIES[tag]
    lo, hi = CHECK_PARTS[p], CHECK_PARTS[p + 1]
    doc = fill(f'The kernel checks `remainderRowCheck` of the rows `{lo}` to `{hi - 1}` of the '
               f'component `{k}` of the remainder of the tables `Q` of the {tag.lower()} family, '
               f'shift `{n}/{d}`, guard exponents `{g_mix}` and `{g_sw}`. Written by {SCRIPT}.')
    return HEADER + f"""
public import {GEN}.{tag}.EnergyData
public import {GEN}.{tag}.QRows
public import {GEN}.ConversionRows
public import CAS.Numerics.Tactic
meta import {GEN}.{tag}.EnergyData
meta import {GEN}.{tag}.QRows
meta import {GEN}.ConversionRows

/-!
# The remainder check of the {tag.lower()} family, component {k}, rows {lo} to {hi - 1}

{doc}
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.{tag}

/-- The rows `{lo}` to `{hi - 1}` of the component `{k}` pass the remainder check. -/
theorem remainder{k}_check{p} (j : Fin {hi - lo}) :
    remainderRowCheck energyDataTable qRowAt convRowsAt convSumAt {n} {d} {g_mix} {g_sw} {k}
      ({lo} + j) = true := by
  revert j
  cega [fast, batch := {hi - lo}]

end NavierStokes.Nonuniqueness.Shifted.{tag}
"""


def remainder_assembly(tag):
    n, d, g_mix, g_sw = FAMILIES[tag]
    imports = '\n'.join(f'public import {GEN}.{tag}.Remainder{k}Part{p}'
                        for k in range(3) for p in range(len(CHECK_PARTS) - 1))
    cases = []
    for k in range(3):
        lines = [f'  · -- component {k}']
        last = len(CHECK_PARTS) - 2
        for p in range(last):
            lines += [f'    rcases lt_or_ge i {CHECK_PARTS[p + 1]} with h | h',
                      f'    · have := remainder{k}_check{p} ⟨i - {CHECK_PARTS[p]}, by omega⟩',
                      f'      rwa [Nat.add_sub_cancel\' (by omega)] at this']
        lines += [f'    have := remainder{k}_check{last} ⟨i - {CHECK_PARTS[last]}, by omega⟩',
                  f'    rwa [Nat.add_sub_cancel\' (by omega)] at this']
        cases.append('\n'.join(lines))
    cases = '\n'.join(cases)
    doc = fill(f'The remainder of the tables `Q` of the {tag.lower()} family, shift `{n}/{d}`: '
               f'every row of every component passes the kernel check (`remainder_check`, from '
               f'`Remainder*Part*`), so every remainder coefficient `Q - P / 4 + ({n}/{d}) W` is '
               f'at most `2^-36` (`abs_remainderCoeff_le`); the top radial row of every stored '
               f'field is the zero row (`radial_top_check`), so the remainder field of every '
               f'field has energy at most `π³ 22³ / 4 · 3 · 301 · 150 · 2^-72` '
               f'(`integral_norm_remainderField_sq_le`). Written by {SCRIPT}.')
    return HEADER + f"""
{imports}
public import {GEN}.RemainderEnergy
public import CAS.Numerics.Tactic
meta import {GEN}.{tag}.Family

/-!
# The remainder of the tables of the {tag.lower()} family

{doc}
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.{tag}

open MeasureTheory Real CAS.Numerics

/-- The top radial row of every stored field is the zero row. -/
theorem radial_top_check (a : Fin 25) : (tablesN a).radial.getNat 299 = biasRow 40 150 := by
  revert a
  cega [fast, batch := 25]

/-- The top radial row of every stored field vanishes. -/
theorem radial_top_eq_zero {{a : ℕ}} (ha : a < 25) (m : Fin 300) (l : Fin 150)
    (hm : (m : ℕ) + 1 = 300) : (family.fieldN a).radial m l = 0 :=
  fieldN_radial_top_eq_zero ha (radial_top_check ⟨a, ha⟩) m l hm

/-- Every row of every component passes the remainder check. -/
theorem remainder_check {{k : ℕ}} (hk : k < 3) {{i : ℕ}} (hi : i < 301) :
    remainderRowCheck energyDataTable qRowAt convRowsAt convSumAt {n} {d} {g_mix} {g_sw} k i =
      true := by
  interval_cases k
{cases}

/-- **The remainder coefficients of the {tag.lower()} family** are at most `2^-36`. -/
theorem abs_remainderCoeff_le {{a : ℕ}} (ha : a < 25) (k : Fin 3) (i : Fin 301) (j : Fin 150) :
    |remainderCoeff family qRowAt ({n} / {d}) a k i j| ≤ 1 / 2 ^ 36 := by
  have h := Shifted.abs_remainderCoeff_le isDataTable (n := {n}) (d := {d}) (gMix := {g_mix})
    (gSw := {g_sw}) (by norm_num) (by norm_num) (by norm_num)
    (fun k hk i hi ↦ remainder_check hk hi) (by norm_num) (by norm_num) (η := 1 / 2 ^ 36)
    (by norm_num) (by norm_num) ha k i j
  norm_num at h ⊢
  exact h

/-- **The energy of the remainder fields of the {tag.lower()} family.** -/
theorem integral_norm_remainderField_sq_le {{a : ℕ}} (ha : a < 25) :
    ∫ x, ‖remainderField family qRowAt ({n} / {d}) a x‖ ^ 2 ≤
      π ^ 3 * 22 ^ 3 / 4 * (3 * 301 * 150 * (1 / 2 ^ 36) ^ 2) :=
  integral_norm_remainderField_sq_le_of_abs_le qRowAt _ (radial_top_eq_zero ha)
    (abs_remainderCoeff_le ha)

end NavierStokes.Nonuniqueness.Shifted.{tag}
"""


def files(tag):
    base = ROOT / 'Eigenvalue' / 'Shifted'
    if tag is None:
        return {base / 'ConversionRows.lean': conversion_rows()}
    out = {}
    for k in range(3):
        for p in range(len(Q_PARTS) - 1):
            out[base / tag / f'QRows{k}Part{p}.lean'] = q_rows(tag, k, p)
        for p in range(len(CHECK_PARTS) - 1):
            out[base / tag / f'Remainder{k}Part{p}.lean'] = remainder_cert(tag, k, p)
    out[base / tag / 'QRows.lean'] = q_lookup(tag)
    out[base / tag / 'Remainder.lean'] = remainder_assembly(tag)
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--tag', choices=sorted(FAMILIES))
    ap.add_argument('--write', action='store_true')
    a = ap.parse_args()
    bad = 0
    for path, text in files(a.tag).items():
        if a.write:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text)
        elif not path.exists() or path.read_text() != text:
            print('differs:', path.relative_to(ROOT)); bad += 1
    sys.exit(1 if bad else 0)


if __name__ == '__main__':
    main()
