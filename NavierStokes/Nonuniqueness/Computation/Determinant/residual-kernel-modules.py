#!/usr/bin/env python3
"""Lean modules of the residual kernel (the residual Gram of the determinant route).

Parameters (fixed here): L = 150 angular indices, rows of the coefficients of one frequency parity
on the window 300 (300 odd, 301 even) above a low slot distinct for every row, at 2^52 in slots
of 160 bits, entries bounded by 2^70.

--write writes
  Determinant/Data/ResidualFamily<f>.lean      the 150 packed rows `resFamRow f l` of family
                                               f < 18, computed during elaboration, their list
                                               and their sum;
  Determinant/Certificates/ResidualFamily<f>Part<k>.lean
                                               the kernel compares the stored rows of one range of
                                               indices with their definition and checks the bound
                                               2^70 by `signedGuardCheck`.
The node modules Determinant/Certificates/ResidualNodes/Nodes<k>.lean, twenty-five nodes each
checked one after the other (about 170 s and 4.3 GB per module), are written through `mark`
of scripts/precomputed.py: their packed pairings are precomputed literals (`precomputed%`) with
the size and hash of their data files (`0 0x0` before `scripts/precomputed.py write`).
Without --write the script compares the files on disk with the generated text.
"""
import argparse, importlib.util, re, sys, textwrap
from pathlib import Path
_spec = importlib.util.spec_from_file_location(
    'precomputed', Path(__file__).resolve().parents[4] / 'scripts' / 'precomputed.py')
precomputed = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(precomputed)

HERE = Path(__file__).resolve().parent
DET = HERE.parent.parent / 'Determinant'
L, W, QK, GBITS = 150, 160, 52, 71
ODD_FAM = {0, 1, 2, 6, 7, 8, 9, 10, 15, 16}



SHIFTED = 'NavierStokes.Nonuniqueness.Eigenvalue.Shifted'
ZERO_DATA = 'Shifted.dataFast Shifted.Zero.family'
ZERO_PRESS = 'Shifted.pressFast Shifted.Zero.family'


def reflow_doc(text):
    """Reflow the paragraphs of the module docstring to 100 columns when a line is longer."""
    m = re.search(r'/-!\n(.*?)\n-/', text, re.S)
    if not m or all(len(l) <= 100 for l in m.group(1).split('\n')):
        return text
    out = []
    for para in m.group(1).split('\n\n'):
        lines = para.split('\n')
        if any(l.startswith(('#', '*', '- ', '|', '  ', '```')) for l in lines) or not para:
            out.append(para); continue
        keep = re.sub(r'`[^`]*`', lambda c: c.group(0).replace(' ', '\u00a0'), ' '.join(para.split()))
        out.append(textwrap.fill(keep, 100, break_long_words=False, break_on_hyphens=False)
                   .replace('\u00a0', ' '))
    return text[:m.start(1)] + '\n\n'.join(out) + text[m.end(1):]

def famslots(f):
    """The stored slots of a row of family f: the low slot and the coefficients of its parity."""
    return (300 if f in ODD_FAM else 301) + 1
NFAM = 18
FAM_PARTS = [0, 75, 150]
HEADER = """/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/
module
"""
NS = 'NavierStokes.Nonuniqueness.Determinant'
PKG = 'NavierStokes.Nonuniqueness.Determinant'
FAMNAME = ['the scalar rows', 'the polar rows over -2μ', 'the polar derivative rows over -2μ',
           'the swirl rows', 'the angular Laplacian rows of the swirl', 'the swirl derivative rows',
           'the swirl quotients', 'the pressure rows', 'the pressure derivative rows',
           'μ times the scalar rows', 'μ times the polar rows over -2μ',
           'the profile scalar rows', 'the profile scalar derivative rows',
           'the profile polar rows', 'the profile polar derivative rows', 'the profile swirl rows',
           'the profile swirl derivative rows', 'the profile swirl quotients']


def para(text):
    """A paragraph wrapped at 100 characters, without breaking inside code spans."""
    words, lines, cur = text.split(' '), [], ''
    for w in words:
        if cur and len(cur) + 1 + len(w) > 100:
            lines.append(cur); cur = w
        else:
            cur = (cur + ' ' + w) if cur else w
    lines.append(cur)
    return '\n'.join(lines)


def wrap_items(items, indent):
    """Comma separated items in lines of at most 100 characters."""
    lines, cur = [], ''
    for i, it in enumerate(items):
        piece = it + (',' if i < len(items) - 1 else '')
        if cur and len(indent) + len(cur) + 1 + len(piece) > 99:
            lines.append(cur); cur = piece
        else:
            cur = (cur + ' ' + piece) if cur else piece
    lines.append(cur)
    return ('\n' + indent).join(lines)


def declaration_doc(text):
    """A declaration docstring whose lines fit the surrounding Lean source."""
    text = re.sub(r'`[^`]*`', lambda m: m.group(0).replace(' ', '\u00a0'), text)
    return textwrap.fill(text, width=97, initial_indent='/-- ',
                         break_long_words=False, break_on_hyphens=False).replace('\u00a0', ' ') + ' -/\n'


def family_data(f):
    defs = '\n\n'.join(f'/-- Stored row `{l}` of family `{f}`. -/\ndef resFam{f}_{l} : ℕ :=\n'
                       f'  nat_literal_priv% (resFamRow {f} {l})' for l in range(L))
    items = wrap_items([f'resFam{f}_{l}' for l in range(L)], '    ')
    return HEADER + f"""
public import CAS.Numerics.NatLiteralPrivate
import {PKG}.ResidualFamilies
import CAS.Numerics.PackedListComb
meta import {PKG}.ResidualFamilies
meta import CAS.Numerics.PackedListComb

/-!
# Stored angular rows of the residual kernel, family {f}

{para(f"The {L} packed rows `resFamRow {f} l`, `l < {L}`, of family `{f}` ({FAMNAME[f]}), computed during elaboration, their list from the first and its sum. Written by `Computation/Determinant/residual-kernel-modules.py`.")}
-/

@[expose] public section

set_option Elab.async false

namespace {NS}

open CAS.Numerics

{defs}

/-- The stored rows of family `{f}` from the first. -/
def resFamList{f} : List ℕ :=
  [{items}]

/-- The sum of the stored rows of family `{f}`. -/
def resFamSum{f} : ℕ :=
  nat_literal_priv% (listRowSum resFamList{f})

end {NS}
"""


def family_cert(f, k):
    lo, hi = FAM_PARTS[k], FAM_PARTS[k + 1]
    thms = '\n\n'.join(
        declaration_doc(f'Stored angular row `{l}` of residual family `{f}` ({FAMNAME[f]}) '
                        f'equals `resFamRow {f} {l}` and satisfies the `{famslots(f)}`-slot '
                        f'signed guard with parameter `{GBITS}` (bound `2^{GBITS - 1}`) '
                        f'in `{W}`-bit slots.') +
        f'theorem resFam{f}_{l}_check :\n    resFam{f}_{l} = resFamRow {f} {l} ∧ '
        f'signedGuardCheck {W} {GBITS} {famslots(f)} resFam{f}_{l} = true := by\n  decide +kernel'
        for l in range(lo, hi))
    extra = ''
    if k == len(FAM_PARTS) - 2:
        extra = ('\n\n' + declaration_doc(f'The stored sum of residual family `{f}` '
                       f'({FAMNAME[f]}) equals the packed row sum of `resFamList{f}`.') +
                 f'theorem resFamSum{f}_check : resFamSum{f} = listRowSum resFamList{f} := by\n'
                 f'  decide +kernel')
    return HEADER + f"""
public import {PKG}.Data.ResidualFamily{f}
public import {PKG}.ResidualFamilies
public import CAS.Numerics.PackedListComb

/-!
# The stored angular rows of family {f}, indices {lo} to {hi - 1}

Every stored row of family `{f}` in this range is its packed definition and every entry is at most
`2 ^ {GBITS - 1}` in absolute value{', and the stored sum is the sum of the rows' if extra else ''}.
Written by `Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace {NS}

open CAS.Numerics

{thms}{extra}

end {NS}
"""


FAM_ROWS_GROUP = 6


def family_rows(g):
    """The checks of the stored rows of the families `6 g` to `6 g + 5` by index (one kernel check
    per row in the parts: a single check of 75 rows costs ten times more, its cache holding every
    row)."""
    fams = range(FAM_ROWS_GROUP * g, FAM_ROWS_GROUP * (g + 1))
    imps = '\n'.join(f'public import {PKG}.Certificates.ResidualFamily{f}Part{k}'
                     for f in fams for k in range(len(FAM_PARTS) - 1))
    thms = []
    for f in fams:
        cases = '\n'.join(f'  · exact resFam{f}_{l}_check' for l in range(L))
        thms.append(declaration_doc(f'For `l < {L}`, row `l` of residual family `{f}` '
                                    f'({FAMNAME[f]}), read from the first list entry, equals '
                                    f'`resFamRow {f} l` and satisfies the `{famslots(f)}`-slot '
                                    f'signed guard with parameter `{GBITS}` '
                                    f'(bound `2^{GBITS - 1}`) in `{W}`-bit slots.') +
                    f"""theorem resFamList{f}_getD {{l : ℕ}} (hl : l < {L}) :
    resFamList{f}.getD l 0 = resFamRow {f} l ∧
      signedGuardCheck {W} {GBITS} {famslots(f)} (resFamList{f}.getD l 0) = true := by
  interval_cases l
{cases}""")
    body = '\n\n'.join(thms)
    return HEADER + f"""
{imps}
import Mathlib.Tactic.IntervalCases

/-!
# The stored angular rows of the families {fams[0]} to {fams[-1]} by index

{para(f"For every family `{fams[0]} ≤ f ≤ {fams[-1]}` and index `l < {L}`, the stored row `l` of the list of family `f` is `resFamRow f l` and every entry is at most `2 ^ {GBITS - 1}` in absolute value (the checks of `Certificates/ResidualFamily<f>Part<k>` by index). Written by `Computation/Determinant/residual-kernel-modules.py`.")}
-/

@[expose] public section

namespace {NS}

open CAS.Numerics

{body}

end {NS}
"""


DATA_ROWS = [301, 302, 301, 300]
ENERGY_PARTS = {0: [0, 101, 201, 301], 1: [0, 101, 202, 302], 2: [0, 101, 201, 301]}
PRESS_PARTS = [0, 100, 200, 300]
PROF_ROWS = [1200, 1201, 1200]
PROF_PARTS = {0: [0, 400, 800, 1200], 1: [0, 400, 800, 1201], 2: [0, 400, 800, 1200]}
PROF_DEF = ['fluidRadialRowAt', 'fluidDivergenceRow', 'fluidSwirlRowAt']
PROF_NAME = ['radial rows', 'polar stencil rows', 'swirl rows']


def pressure_data(k):
    lo, hi = PRESS_PARTS[k], PRESS_PARTS[k + 1]
    defs = '\n\n'.join(f'/-- Stored pressure row `{m}`. -/\ndef pressData_{m} : ℕ :=\n'
                       f'  nat_literal_priv% ({ZERO_PRESS} {m})' for m in range(lo, hi))
    return reflow_doc(HEADER + f"""
public import CAS.Numerics.NatLiteralPrivate
import {SHIFTED}.ResidualPressureData
import {SHIFTED}.Zero.Family
meta import {SHIFTED}.ResidualPressureData
meta import {SHIFTED}.Zero.Family

/-!
# Stored pressure rows of the residual kernel, rows {lo} to {hi - 1}

The packed pressure rows `{ZERO_PRESS} m`, `{lo} ≤ m < {hi}`, of the 25 stored odd fields (slot
`150 a + l` of 128 bits), computed during elaboration. Written by
`Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace {NS}

open CAS.Numerics

{defs}

end {NS}
""")


FIELD_PARTS = {0: [0, 101, 201, 301], 1: [0, 101, 202, 302], 2: [0, 101, 201, 301]}


def field_rows(s, k):
    lo, hi = FIELD_PARTS[s][k], FIELD_PARTS[s][k + 1]
    defs = '\n\n'.join(f'/-- Stored data row `{m}` of source `{s}`. -/\ndef resFieldRow{s}_{m} : ℕ :=\n'
                       f'  nat_literal_priv% ({ZERO_DATA} {s} {m})' for m in range(lo, hi))
    return HEADER + f"""
public import CAS.Numerics.NatLiteralPrivate
import {SHIFTED}.EnergyData
import {SHIFTED}.Zero.Family
meta import {SHIFTED}.EnergyData
meta import {SHIFTED}.Zero.Family

/-!
# Stored data rows of the residual kernel, source {s}, rows {lo} to {hi - 1}

{para(f"The packed data rows `{ZERO_DATA} {s} m`, `{lo} ≤ m < {hi}`, of the 25 stored odd fields (slot `150 a + l` of 128 bits), computed during elaboration. They copy the energy data rows in modules whose consumers need no other import. Written by `Computation/Determinant/residual-kernel-modules.py`.")}
-/

@[expose] public section

set_option Elab.async false

namespace {NS}

{defs}

end {NS}
"""


def field_rows_cert(s):
    return HEADER + f"""
public import {PKG}.Data.ResidualFieldLists
public import {PKG}.EnergyDataStored
public import CAS.Numerics.PackedListComb

/-!
# The stored data rows of source {s} are the energy data rows

{para(f"The data list of source `{s}`, read from its first row, is the stored energy data row `energyDataTable {s} m` row by row (one check, `listCheckFrom`). Written by `Computation/Determinant/residual-kernel-modules.py`.")}
-/

@[expose] public section

set_option Elab.async false

namespace {NS}

open CAS.Numerics

{declaration_doc(f'The stored rows of source `{s}`, read from `resData{s}.reverse` starting '
                 f'at indices `0 ≤ m < {DATA_ROWS[s]}`, agree with `energyDataTable {s}` row by row.')}theorem resData{s}_check :
    listCheckFrom (energyDataTable {s}) (fun _ ↦ true) 0 resData{s}.reverse = true := by
  decide +kernel

end {NS}
"""


def field_lists():
    mods = ([f'{PKG}.Data.ResidualFieldRows{s}Part{k}' for s in range(3) for k in range(3)] +
            [f'{PKG}.Data.ResidualPressureData{k}' for k in range(3)])
    # the sums evaluate the stored rows, so their modules are also imported for compiled code
    imps = '\n'.join([f'public import {m}' for m in mods] + [f'meta import {m}' for m in mods])
    lists = []
    for s in range(4):
        n = DATA_ROWS[s]
        name = 'resFieldRow{}'.format(s) if s < 3 else 'pressData'
        items = wrap_items([f'{name}_{m}' for m in reversed(range(n))], '    ')
        what = ['the radial c-forms', 'the polar stencil c-forms', 'the swirl c-forms',
                'the pressure rows'][s]
        lists.append(f"""/-- The data rows of source `{s}` ({what}) from the last. -/
def resData{s} : List ℕ :=
  [{items}]

/-- The sum of the data rows of source `{s}`. -/
def resDataSum{s} : ℕ :=
  nat_literal_priv% (listRowSum resData{s})""")
    body = '\n\n'.join(lists)
    return HEADER + f"""
{imps}
import CAS.Numerics.PackedListComb
meta import CAS.Numerics.PackedListComb

/-!
# The data rows of the residual kernel as lists

The stored data rows of the four sources (the energy data rows of the radial, stencil and swirl
c-forms and the pressure rows), each list from the last row, and their sums computed during
elaboration. Written by `Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace {NS}

open CAS.Numerics

{body}

end {NS}
"""


def field_lists_cert():
    thms = '\n\n'.join(
        declaration_doc(f'Pressure rows `{PRESS_PARTS[k]} ≤ m < {PRESS_PARTS[k + 1]}`, '
                        f'read from `resData3.reverse`, agree with `{ZERO_PRESS} m` '
                        f'and satisfy `dataGuard`.') +
        f'theorem pressData_check{k} :\n    listCheckFrom ({ZERO_PRESS}) dataGuard {PRESS_PARTS[k]}\n'
        f'      ((resData3.reverse.drop {PRESS_PARTS[k]}).take '
        f'{PRESS_PARTS[k + 1] - PRESS_PARTS[k]}) = true := by\n  decide +kernel' for k in range(3))
    sums = '\n\n'.join(declaration_doc(f'The stored sum of source `{s}` equals the packed row '
                                         f'sum of `resData{s}`.') +
                        f'theorem resDataSum{s}_check : resDataSum{s} = listRowSum resData{s} := by\n'
                        f'  decide +kernel' for s in range(4))
    return HEADER + f"""
public import {PKG}.Data.ResidualFieldLists
public import {SHIFTED}.ResidualPressureData
public import {SHIFTED}.Zero.Family
public import CAS.Numerics.PackedListComb

/-!
# The stored pressure rows and the data sums

Every stored pressure row is its packed definition with entries at most `2 ^ 44` in absolute
value (one check per hundred rows, `listCheckFrom`), and the stored sums of the four data lists
are their sums. Written by
`Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace {NS}

open CAS.Numerics

{thms}

{sums}

end {NS}
"""


def profile_rows(s, k):
    lo, hi = PROF_PARTS[s][k], PROF_PARTS[s][k + 1]
    defs = '\n\n'.join(f'/-- Stored profile row `{m}` of source `{s}`. -/\ndef profRow{s}_{m} : ℕ :=\n'
                       f'  nat_literal_priv% (NavierStokes.SpectralProfile.{PROF_DEF[s]} {m})'
                       for m in range(lo, hi))
    return HEADER + f"""
public import CAS.Numerics.NatLiteralPrivate
import NavierStokes.Nonuniqueness.Profile.FluidCompensationData
meta import NavierStokes.Nonuniqueness.Profile.FluidCompensationData

/-!
# Stored profile rows of the residual kernel, source {s}, rows {lo} to {hi - 1}

{para(f"The {PROF_NAME[s]} `{PROF_DEF[s]} m`, `{lo} ≤ m < {hi}`, of the refined candidate (150 slots of 232 bits, numerators at `2^136`) as separate literals, computed during elaboration. Written by `Computation/Determinant/residual-kernel-modules.py`.")}
-/

@[expose] public section

set_option Elab.async false

namespace {NS}

{defs}

end {NS}
"""


def profile_lists():
    mods = [f'{PKG}.Data.ResidualProfileRows{s}Part{k}' for s in range(3) for k in range(3)]
    imps = '\n'.join([f'public import {m}' for m in mods] + [f'meta import {m}' for m in mods])
    lists = []
    for s in range(3):
        items = wrap_items([f'profRow{s}_{m}' for m in reversed(range(PROF_ROWS[s]))], '    ')
        lists.append(f"""/-- The profile data rows of source `{s}` ({PROF_NAME[s]}) from the last. -/
def resPData{s} : List ℕ :=
  [{items}]

/-- The sum of the profile data rows of source `{s}`. -/
def resPDataSum{s} : ℕ :=
  nat_literal_priv% (listRowSum resPData{s})""")
    body = '\n\n'.join(lists)
    return HEADER + f"""
{imps}
import CAS.Numerics.PackedListComb
meta import CAS.Numerics.PackedListComb

/-!
# The profile data rows of the residual kernel as lists

The stored profile rows of the three sources, each list from the last row, and their sums
computed during elaboration. Written by `Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace {NS}

open CAS.Numerics

{body}

end {NS}
"""


PROF_BATCH = 100


def prof_guard(s, lo):
    """The guard of the profile rows from `lo`: 2^140 for the radial and swirl rows (their bound),
    2^142 for the first hundred polar stencil rows and 2^130 for the others."""
    if s == 1:
        return 143 if lo < 100 else 131
    return 141


def profile_cert(s):
    n = PROF_ROWS[s]
    thms = '\n\n'.join(
        declaration_doc(f'Profile {PROF_NAME[s]} `{lo} ≤ m < {min(lo + PROF_BATCH, n)}` '
                        f'of source `{s}`, read from `resPData{s}.reverse`, agree with '
                        f'`{PROF_DEF[s]} m` and satisfy the `150`-slot signed guard '
                        f'with parameter `{prof_guard(s, lo)}` '
                        f'(bound `2^{prof_guard(s, lo) - 1}`) in `232`-bit slots.') +
        f'theorem resPData{s}_check{k} :\n'
        f'    listCheckFrom NavierStokes.SpectralProfile.{PROF_DEF[s]}\n'
        f'      (signedGuardCheck 232 {prof_guard(s, lo)} 150) {lo}\n'
        f'      ((resPData{s}.reverse.drop {lo}).take {min(PROF_BATCH, n - lo)}) = true := by\n'
        f'  decide +kernel'
        for k, lo in enumerate(range(0, n, PROF_BATCH)))
    guards = ('every entry at most `2 ^ 142` in absolute value in the first hundred rows and '
              '`2 ^ 130` in the others' if s == 1 else
              'every entry at most `2 ^ 140` in absolute value')
    gexpr = '(if m < 100 then 143 else 131)' if s == 1 else '141'
    cases = []
    for k, lo in enumerate(range(0, n, PROF_BATCH)):
        pre = ''
        if s == 1:
            pre = ('simp only [show m < 100 by omega, ↓reduceIte]\n    ' if lo < 100 else
                   'simp only [show ¬ m < 100 by omega, ↓reduceIte]\n    ')
        cases.append(f'  · {pre}exact getD_of_listCheckFrom_take resPData{s}_check{k} (by omega) '
                     f'(by omega) hl')
    nb = (n + PROF_BATCH - 1) // PROF_BATCH
    collect = (f'/-- Row `m` of the profile list of source `{s}`, read from its first row, by index. -/\n'
               f'theorem resPData{s}_getD {{m : ℕ}} (hm : m < {n}) :\n'
               f'    resPData{s}.reverse.getD m 0 = NavierStokes.SpectralProfile.{PROF_DEF[s]} m ∧\n'
               f'      signedGuardCheck 232 {gexpr} 150\n'
               f'        (resPData{s}.reverse.getD m 0) = true := by\n'
               f'  have hl : m < resPData{s}.reverse.length := by\n'
               f'    rw [List.length_reverse, resPData{s}_length]; exact hm\n'
               f'  obtain ⟨q, hq⟩ : ∃ q, q = m / {PROF_BATCH} := ⟨_, rfl⟩\n'
               f'  have hq\' : q < {nb} := by omega\n'
               f'  interval_cases q\n' + '\n'.join(cases))
    return HEADER + f"""
public import {PKG}.Data.ResidualProfileLists
public import NavierStokes.Nonuniqueness.Profile.FluidCompensationData
public import CAS.Numerics.PackedRowSums
import Mathlib.Tactic.IntervalCases

/-!
# The stored profile rows of source {s}

{para(f"The profile list of source `{s}`, read from its first row, is the row it copies with {guards} (one check per hundred rows, `listCheckFrom`), and the stored sum of the list is its sum. Written by `Computation/Determinant/residual-kernel-modules.py`.")}
-/

@[expose] public section

set_option Elab.async false

namespace {NS}

open CAS.Numerics

{thms}

{declaration_doc(f'The stored sum of profile source `{s}` ({PROF_NAME[s]}) equals the packed '
                 f'row sum of `resPData{s}`.')}theorem resPDataSum{s}_check : resPDataSum{s} = listRowSum resPData{s} := by
  decide +kernel

{declaration_doc(f'The stored profile list of source `{s}` ({PROF_NAME[s]}) has `{n}` rows.')}theorem resPData{s}_length : resPData{s}.length = {n} := by
  decide +kernel

{collect}

end {NS}
"""


def trig_data():
    return HEADER + f"""
public import CAS.Numerics.NatLiteralPrivate
import NavierStokes.Nonuniqueness.Profile.TrigTableLiteral1806
meta import NavierStokes.Nonuniqueness.Profile.TrigTableLiteral1806

/-!
# The trigonometric table of the residual kernel

A copy of `trigTableLiteral1806` (the cosines and sines of `jπ/3612` at `2^62`) in a module whose
consumers need no other import. Written by `Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace {NS}

/-- The stored trigonometric table of the nodes. -/
def resTrigLit : ℕ :=
  nat_literal_priv% NavierStokes.SpectralProfile.trigTableLiteral1806

end {NS}
"""


def trig_cert():
    return HEADER + f"""
public import {PKG}.Data.ResidualTrig
public import NavierStokes.Nonuniqueness.Profile.TrigTableLiteral1806

/-!
# The trigonometric table of the residual kernel is the stored table

Written by `Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace {NS}

{declaration_doc('The stored residual trigonometric table equals `trigTableLiteral1806`, '
                 'the packed sine and cosine table for nodes `jπ/3612` at scale `2^62`.')}theorem resTrigLit_eq : resTrigLit = NavierStokes.SpectralProfile.trigTableLiteral1806 := by
  decide +kernel

end {NS}
"""


NODES = 1807
NODES_PER_MODULE = 25


def keep_meta(text, why):
    """The meta imports of `text` (one block of `meta import` lines) after the comment `why`, each
    marked `-- shake: keep`: they register the producers that compiled code runs, which no
    declaration of the module names."""
    lines = text.split('\n')
    i = next(k for k, l in enumerate(lines) if l.startswith('meta import '))
    j = i
    while j < len(lines) and lines[j].startswith('meta import '):
        j += 1
    lines[i:j] = ['', f'-- {why}'] + [f'{l} -- shake: keep' for l in lines[i:j]]
    return '\n'.join(lines)


PRECOMPUTED_WHY = 'Compiled producers for precomputed% verify/write; read mode checks the source term.'


def node_module(k):
    lo, hi = NODES_PER_MODULE * k, min(NODES, NODES_PER_MODULE * (k + 1))
    parts = []
    for j in range(lo, hi):
        st = f'(fun v ↦ residualKernel.stage1 v {j})'
        pst = f'(fun v ↦ residualKernel.profStage1 v {j})'
        parts.append(f"""/-- The packed pairings at the node `{j}`. -/
def resNode{j} : ℕ :=
  nat_literal% (residualRows.nodePack {st}
    {pst} {j})

{declaration_doc(f'At `β = {j}π/3612`, the residual coefficient bounds, profile-series guards '
                 f'and field guards hold for the stored first-stage vectors, and the packed '
                 f'pairings of the `25` odd fields equal `resNode{j}`.')}theorem resNode{j}_check :
    residualRows.nodeCheck {st}
      {pst} {j} resNode{j} = true := by
  decide +kernel""")
    body = '\n\n'.join(parts)
    return keep_meta(precomputed.mark(HEADER + f"""
public import {PKG}.ResidualInstance
public import CAS.Numerics.NatLiteral
meta import {PKG}.ResidualInstance

/-!
# The residual pairings at the nodes {lo} to {hi - 1}

{para(f"For every node `j` of this range, `resNode j` stores the packed pairings of the 25 stored odd fields at `β = jπ/3612` (computed beforehand by the compiled code of `nodePack` and read from its data file by `precomputed%`), and the kernel checks `nodeCheck` with it: the bounds of the node constants, the guards of the series and of the rounded residual rows, and the packed pairings equal to the stored value. Written by `Computation/Determinant/residual-kernel-modules.py`.")}
-/

@[expose] public section

set_option Elab.async false

namespace {NS}

{body}

end {NS}
""", f'{PKG}.Certificates.ResidualNodes.Nodes{k}'), PRECOMPUTED_WHY)


P_ROWS = 301
P_FILE_ROWS = 10
P_PARTS = [0, 80, 160, 240, 301]
P_NAME = ['radial (odd sines in β, cos ((2l+1)θ))', 'polar (odd sines in β, sin ((2l+1)θ))',
          'swirl (odd sines in β, sin ((2l+2)θ))']


P_PREC = 28


def p_rows(c, k):
    lo, hi = P_PARTS[k], P_PARTS[k + 1]
    blocks = range(lo // P_FILE_ROWS, (hi + P_FILE_ROWS - 1) // P_FILE_ROWS)
    parts = []
    for b in blocks:
        n = min(P_ROWS, P_FILE_ROWS * (b + 1)) - P_FILE_ROWS * b
        parts.append(
            f'/-- The rows `{P_FILE_ROWS * b}` to `{P_FILE_ROWS * b + n - 1}` of the component `{c}` of `P` '
            f'at `2^{P_PREC}`. -/\n'
            f'def resPBlock{c}_{b} : Binary64WordTree {n} :=\n'
            f'  hex_rows% 128 3750\n'
            f'    (include_str "../../Computation/Determinant/Data/residual-p/c{c}-{b:02d}.hex")')
        for m in range(P_FILE_ROWS * b, P_FILE_ROWS * b + n):
            parts.append(
                f'/-- Row `{m}` of the component `{c}` of `P` at `2^37`. -/\n'
                f'def resPRow{c}_{m} : ℕ :=\n'
                f'  nat_literal_priv% (Nat.sub (Nat.shiftLeft (resPBlock{c}_{b}.getNat {m % P_FILE_ROWS}) '
                f'{37 - P_PREC})\n'
                f'    (Nat.mul {2 ** (37 - P_PREC) - 1} (biasRow 128 3750)))')
    defs = '\n\n'.join(parts)
    return HEADER + f"""
public import CAS.Numerics.CompactRows
public import CAS.Numerics.NatLiteralPrivate
public import CAS.Numerics.PackedLinearAlgebra
meta import CAS.Numerics.PackedLinearAlgebra

/-!
# The subtracted table `P` of the residual kernel, component {c}, rows {lo} to {hi - 1}

{para(f"The component `{c}` of the table `P` subtracted from the velocity residual of the 25 stored odd fields, the {P_NAME[c]} part: row `m` holds the coefficients of the `β` mode `m`, slot `150 a + l` of 128 bits for the field `a` and the angular index `l`. The rows are read ten at a time at `2^{P_PREC}` from the compact files `Computation/Determinant/Data/residual-p` (written by `Computation/Determinant/residual-p-fit.py`; any table is valid) and stored at `2^37`, the precision of the field data, as `2^{37 - P_PREC}` times the signed slots. Written by `Computation/Determinant/residual-kernel-modules.py`.")}
-/

@[expose] public section

set_option Elab.async false

namespace {NS}

open CAS.Numerics

{defs}

end {NS}
"""


def p_lists():
    mods = [f'{PKG}.Data.ResidualPRows{c}Part{k}' for c in range(3)
            for k in range(len(P_PARTS) - 1)]
    imps = '\n'.join([f'public import {m}' for m in mods] + [f'meta import {m}' for m in mods])
    lists = []
    for c in range(3):
        items = wrap_items([f'resPRow{c}_{m}' for m in reversed(range(P_ROWS))], '    ')
        lists.append(f"""/-- The rows of the component `{c}` of `P` from the last. -/
def resData{4 + c} : List ℕ :=
  [{items}]

/-- The sum of the rows of the component `{c}` of `P`. -/
def resDataSum{4 + c} : ℕ :=
  nat_literal_priv% (listRowSum resData{4 + c})""")
    body = '\n\n'.join(lists)
    return HEADER + f"""
{imps}
public import CAS.Numerics.NatLiteralPrivate
import CAS.Numerics.PackedListComb
meta import CAS.Numerics.PackedListComb

/-!
# The subtracted table `P` as data lists

The rows of the three components of `P` (the data sources `4`, `5`, `6` of the residual kernel),
each list from the last row, and their sums computed during elaboration. Written by
`Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace {NS}

open CAS.Numerics

{body}

end {NS}
"""


def p_cert():
    thms = '\n\n'.join(
        declaration_doc(f'Every stored row of component `{c}` of the subtracted table `P` '
                        f'(source `{4 + c}`) satisfies the `3750`-slot signed guard '
                        f'with parameter `45` (bound `2^44`) in `128`-bit slots.') +
        f'theorem resData{4 + c}_guard : resData{4 + c}.all (signedGuardCheck 128 45 3750) = true := by\n'
        f'  decide +kernel\n\n'
        + declaration_doc(f'The stored sum of component `{c}` of the subtracted table `P` '
                        f'equals the packed row sum of `resData{4 + c}`.') +
        f'theorem resDataSum{4 + c}_check : resDataSum{4 + c} = listRowSum resData{4 + c} := by\n'
        f'  decide +kernel' for c in range(3))
    return HEADER + f"""
public import {PKG}.Data.ResidualPLists
public import CAS.Numerics.PackedLinearAlgebra
public import CAS.Numerics.PackedListComb

/-!
# The rows of the subtracted table `P`

Every row of the three components of `P` has entries at most `2 ^ 44` in absolute value, and the
stored sums of the lists are their sums. Written by
`Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace {NS}

open CAS.Numerics

{thms}

end {NS}
"""


SHARD_MODULES = 2
SHARD_NODES = SHARD_MODULES * NODES_PER_MODULE
NSHARDS = (NODES + SHARD_NODES - 1) // SHARD_NODES


def if_tree(var, leaves, indent):
    """A balanced `if` tree over `leaves`: `log2 n` comparisons per lookup."""
    def go(lo, hi, ind):
        if hi - lo == 1:
            return f'{ind}{leaves[lo]}'
        mid = (lo + hi) // 2
        return (f'{ind}if {var} < {mid} then\n' + go(lo, mid, ind + '  ') + f'\n{ind}else\n' +
                go(mid, hi, ind + '  '))
    return go(0, len(leaves), indent)


def node_check_stmt(j, lit, indent):
    """`nodeCheck` at the node `j` (a Lean term) with the stored value `lit`."""
    return (f'residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v {j})\n'
            f'{indent}  (fun v ↦ residualKernel.profStage1 v {j}) {j} {lit} = true')


def node_shard(g):
    lo, hi = SHARD_NODES * g, min(NODES, SHARD_NODES * (g + 1))
    mods = range(SHARD_MODULES * g, (hi + NODES_PER_MODULE - 1) // NODES_PER_MODULE)
    imps = '\n'.join(f'public import {PKG}.Certificates.ResidualNodes.Nodes{k}' for k in mods)
    tree = if_tree('i', [f'resNode{j}' for j in range(lo, hi)], '  ')
    cases = '\n'.join(f'  · exact resNode{j}_check' for j in range(lo, hi))
    return HEADER + f"""
{imps}
import Mathlib.Tactic.IntervalCases

/-!
# The residual node checks, nodes {lo} to {hi - 1}

{para(f"The stored packed pairings of the node `{lo} + i` (`resNodeLitG{g} i`) and the checks of the nodes {lo} to {hi - 1} (`Certificates/ResidualNodes/Nodes{mods[0]}` to `Nodes{mods[-1]}`) in one statement. Written by `Computation/Determinant/residual-kernel-modules.py`.")}
-/

@[expose] public section

namespace {NS}

/-- The stored packed pairings of the node `{lo} + i`. -/
def resNodeLitG{g} (i : ℕ) : ℕ :=
{tree}

{declaration_doc(f'For `i < {hi - lo}`, node `{lo} + i` satisfies the residual coefficient '
                 f'bounds, profile-series guards and field guards for the stored first-stage '
                 f'vectors, and its packed pairings equal `resNodeLitG{g} i`.')}theorem resShard{g}_check {{i : ℕ}} (hi : i < {hi - lo}) :
    {node_check_stmt(f'({lo} + i)', f'(resNodeLitG{g} i)', '    ')} := by
  interval_cases i
{cases}

end {NS}
"""


def shards_stored():
    imps = '\n'.join(f'public import {PKG}.Certificates.ResidualShards{g}' for g in range(NSHARDS))
    arms = '\n'.join(f'  | {g} => resNodeLitG{g} (j % {SHARD_NODES})' for g in range(NSHARDS - 1))
    arms += f'\n  | _ => resNodeLitG{NSHARDS - 1} (j % {SHARD_NODES})'
    cases = []
    for g in range(NSHARDS):
        n = min(NODES, SHARD_NODES * (g + 1)) - SHARD_NODES * g
        cases.append(f'  · have := resShard{g}_check (show j % {SHARD_NODES} < {n} by omega)\n'
                     f'    rwa [show {SHARD_NODES * g} + j % {SHARD_NODES} = j by omega] at this')
    cases = '\n'.join(cases)
    return HEADER + f"""
{imps}
import Mathlib.Tactic.IntervalCases

/-!
# The residual node checks

{para(f"The stored packed pairings of the node `j < {NODES}` (`resNodeLitN j`) and the check of every node (`resNode_check`): the bounds of the node constants, the guards of the series and of the rounded residual rows, and the packed pairings equal to the stored value. Written by `Computation/Determinant/residual-kernel-modules.py`.")}
-/

@[expose] public section

namespace {NS}

/-- The stored packed pairings of the node `j`. -/
def resNodeLitN (j : ℕ) : ℕ :=
  match j / {SHARD_NODES} with
{arms}

{declaration_doc(f'For `j < {NODES}`, node `j` satisfies the residual coefficient bounds, '
                 f'profile-series guards and field guards for the stored first-stage vectors, '
                 f'and its packed pairings equal `resNodeLitN j`.')}theorem resNode_check {{j : ℕ}} (hj : j < {NODES}) :
    {node_check_stmt('j', '(resNodeLitN j)', '    ')} := by
  unfold resNodeLitN
  have hg : j / {SHARD_NODES} < {NSHARDS} := by omega
  interval_cases hq : j / {SHARD_NODES}
{cases}

end {NS}
"""


def files():
    out = {}
    for f in range(NFAM):
        out[DET / 'Data' / f'ResidualFamily{f}.lean'] = family_data(f)
        for k in range(len(FAM_PARTS) - 1):
            out[DET / 'Certificates' / f'ResidualFamily{f}Part{k}.lean'] = family_cert(f, k)
    for g in range(NFAM // FAM_ROWS_GROUP):
        out[DET / 'Certificates' / f'ResidualFamilyRows{g}.lean'] = family_rows(g)
    for k in range(3):
        out[DET / 'Data' / f'ResidualPressureData{k}.lean'] = pressure_data(k)
    for s in range(3):
        for k in range(3):
            out[DET / 'Data' / f'ResidualFieldRows{s}Part{k}.lean'] = field_rows(s, k)
        out[DET / 'Certificates' / f'ResidualFieldRows{s}.lean'] = field_rows_cert(s)
    out[DET / 'Data' / 'ResidualTrig.lean'] = trig_data()
    out[DET / 'Certificates' / 'ResidualTrig.lean'] = trig_cert()
    out[DET / 'Data' / 'ResidualFieldLists.lean'] = field_lists()
    out[DET / 'Certificates' / 'ResidualFieldLists.lean'] = field_lists_cert()
    for s in range(3):
        for k in range(3):
            out[DET / 'Data' / f'ResidualProfileRows{s}Part{k}.lean'] = profile_rows(s, k)
        out[DET / 'Certificates' / f'ResidualProfileRows{s}.lean'] = profile_cert(s)
    out[DET / 'Data' / 'ResidualProfileLists.lean'] = profile_lists()
    for c in range(3):
        for k in range(len(P_PARTS) - 1):
            out[DET / 'Data' / f'ResidualPRows{c}Part{k}.lean'] = p_rows(c, k)
    out[DET / 'Data' / 'ResidualPLists.lean'] = p_lists()
    out[DET / 'Certificates' / 'ResidualPRows.lean'] = p_cert()
    for k in range((NODES + NODES_PER_MODULE - 1) // NODES_PER_MODULE):
        out[DET / 'Certificates' / 'ResidualNodes' / f'Nodes{k}.lean'] = node_module(k)
    for g in range(NSHARDS):
        out[DET / 'Certificates' / f'ResidualShards{g}.lean'] = node_shard(g)
    out[DET / 'ResidualShardsStored.lean'] = shards_stored()
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--write', action='store_true')
    ap.add_argument('--only', default=None, help='comma separated family indices')
    ap.add_argument('--match', default=None, help='only files whose name contains this')
    a = ap.parse_args()
    fs = files()
    if a.only is not None:
        keep = {int(x) for x in a.only.split(',')}
        fs = {p: t for p, t in fs.items()
              if any(p.name in (f'ResidualFamily{f}.lean',) or p.name.startswith(f'ResidualFamily{f}Part')
                     for f in keep)}
    if a.match is not None:
        fs = {p: t for p, t in fs.items() if a.match in p.name}
    bad = 0
    for p, t in fs.items():
        if a.write:
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_text(t)
        elif not p.exists() or p.read_text() != t:
            print('differs:', p); bad += 1
    print(('wrote' if a.write else 'checked'), len(fs), 'files', '' if a.write else f'{bad} differ')
    return 1 if bad else 0


if __name__ == '__main__':
    sys.exit(main())
