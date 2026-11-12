#!/usr/bin/env python3
"""Generate the pointwise map-norm data of the even fields (Profile/FiniteRank/EvenSup).

Usage: generate-even-sup.py STAGE... [--eval-file=PATH] [--moments=PATH] [--zdesign=PATH]
    [--design=PATH]

Stages: `theta` writes the angular rows in slots of width 300 (ThetaWide0-6, one kind per
module, each with its kernel check against the widened rows of width 233) and the join
ThetaWide; `combined` writes the data rows of the 19 combined fields psi_k = sum_j Z_jk phi_j
(CombinedData{g}{h} by chunk group and half of the fields, the join Combined, the checks CombinedCheck{A}{g} by array
and group, kernel reduction) and CombinedFieldRows (FieldRows of every combined field);
`momentEval` writes the Lean script (`--eval-file`) that evaluates the moment bounds of the
tables of cos(beta) times the combined velocities, and `moments` reads its output (`--moments`)
and writes MomentData, the checks MomentRad{k}, MomentPol{k}{h}, MomentSw{g} (kernel reduction)
and the join MomentJoin; `rowDesign` chooses the beta rows of the pointwise bound on a float grid
and their bounds (`--zdesign` the map design of generate-even-mass.py, output `--design`), and
`rows` writes SupRowData, the row checks SupRows{n} (kernel reduction) and the join SupRowJoin.
"""
import json
import sys
import textwrap
from pathlib import Path

HERE = Path(__file__).resolve().parent
WT = HERE.parents[3]
DIR = WT / 'NavierStokes/Nonuniqueness/Profile/FiniteRank/EvenSup'
NS = 'NavierStokes.Nonuniqueness.FiniteRank.EvenSup'
P = 'NavierStokes.Nonuniqueness.Profile'
HDR = '''/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

'''
OPEN = ('open CAS.Numerics NavierStokes.Nonuniqueness.FiniteRank\n'
        'open NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction\n\n')
NCHUNK = 38            # chunks of eight rows: rows 0 to 303
GROUPS = [list(range(6 * g, min(6 * g + 6, NCHUNK))) for g in range(7)]
ROWS = [300, 301, 300]  # radial, polar, swirl rows


def theorem_doc(text):
    """Wrap a declaration docstring without splitting inline code."""
    parts = text.split('`')
    for i in range(1, len(parts), 2):
        parts[i] = parts[i].replace(' ', '\u00a0')
    text = '`'.join(parts)
    return textwrap.fill(f'/-- {text} -/', 100, break_long_words=False,
                         break_on_hyphens=False).replace('\u00a0', ' ') + '\n'


def wrap_list(names, indent='    '):
    rows, cur = [], indent + '['
    for i, nm in enumerate(names):
        piece = nm + (', ' if i < len(names) - 1 else ']')
        if len(cur) + len(piece.rstrip()) > 100:
            rows.append(cur.rstrip())
            cur = indent
        cur += piece
    rows.append(cur)
    return '\n'.join(rows)


def cond_chain(var, n, item, last_indent='  '):
    out = []
    for i in range(n - 1):
        out.append(f'{last_indent}cond (Nat.beq {var} {i}) ({item(i)}) <|')
    out.append(f'{last_indent}{item(n - 1)}')
    return '\n'.join(out)


def theta():
    for kappa in range(7):
        names = [f'thetaWideChunk{kappa}_{c}' for c in range(19)]
        defs = ''.join(f'/-- Angular rows `{8 * c}` to `{8 * c + 7}` of kind `{kappa}`, width `300`. -/\n'
                       f'def thetaWideChunk{kappa}_{c} : ℕ :=\n'
                       f'  nat_literal% (thetaWideChunkBuild {kappa} {c})\n\n' for c in range(19))
        (DIR / f'ThetaWide{kappa}.lean').write_text(
            HDR + f'public import {P}.FiniteRank.EvenSup.Defs\n'
            'public import CAS.Numerics.NatLiteral\n'
            f'meta import {P}.FiniteRank.EvenSup.Defs\n\n'
            f'/-!\n# The angular rows of kind {kappa} in slots of width 300\n\n'
            'The stored rows are the angular rows of width `233` moved to slots of width `300`\n'
            f'(`thetaWideStored{kappa}_check`, kernel reduction).\n-/\n\n'
            '@[expose] public section\n\n' + f'namespace {NS}\n\n' + OPEN + defs +
            f'/-- The stored chunks of kind `{kappa}`. -/\n'
            f'def thetaWideChunks{kappa} : List ℕ :=\n{wrap_list(names)}\n\n'
            f'set_option maxRecDepth 100000 in\n'
            + theorem_doc(
                f'For angular kind `{kappa}` and `l < 150`, the stored 613-slot row equals '
                f'`thetaWideRow {kappa} l`, widening the signed slots from 233 to 300 bits.') +
            f'theorem thetaWideStored{kappa}_check : natAll 150 (fun l ↦ Nat.beq\n'
            f'    (slot (300 * 613) (l % 8) (thetaWideChunks{kappa}.getD (l / 8) 0))\n'
            f'    (thetaWideRow {kappa} l)) = true := by\n'
            '  decide +kernel\n\n' + f'end {NS}\n')
    chain = cond_chain('κ', 7, lambda i: f'thetaWideChunks{i}')
    (DIR / 'ThetaWide.lean').write_text(
        HDR + ''.join(f'public import {P}.FiniteRank.EvenSup.ThetaWide{k}\n' for k in range(7)) +
        f'public import {P}.FiniteRank.EvenInteraction.Fields\n\n'
        '/-!\n# The angular rows in slots of width 300\n\n'
        'The stored rows `thetaWideStored κ l` are the widened angular rows, so they inherit\n'
        '`AngularRowsSound` (`evenAngularRowsSoundWide`).\n-/\n\n'
        '@[expose] public noncomputable section\n\n' + f'namespace {NS}\n\n' + OPEN +
        '/-- The stored chunks of kind `κ`. -/\n'
        f'def thetaWideChunks (κ : ℕ) : List ℕ :=\n{chain}\n\n'
        '/-- The stored angular row of kind `κ` and index `l`, width `300`. -/\n'
        'def thetaWideStored (κ l : ℕ) : ℕ :=\n'
        '  slot (300 * 613) (l % 8) ((thetaWideChunks κ).getD (l / 8) 0)\n\n'
        + theorem_doc(
            'For `κ < 7` and `l < 150`, the stored angular row preserves all 613 signed '
            'values when widened from 233 to 300 bits.') +
        'theorem thetaWideStored_eq {κ l : ℕ} (hκ : κ < 7) (hl : l < 150) :\n'
        '    thetaWideStored κ l = DecayingCoefficients.widenRow 233 300 10 613 (thetaRow κ l) := by\n'
        '  have h : ∀ κ < 7, natAll 150 (fun l ↦ Nat.beq\n'
        '      (slot (300 * 613) (l % 8) ((thetaWideChunks κ).getD (l / 8) 0))\n'
        '      (thetaWideRow κ l)) = true := by\n'
        '    intro κ hκ\n'
        '    interval_cases κ\n'
        '    exacts [' + wrap_list([f'thetaWideStored{k}_check' for k in range(7)], '      ').strip()[1:]
        + '\n'
        '  exact Nat.eq_of_beq_eq_true (natAll_spec (h κ hκ) hl)\n\n'
        'set_option exponentiation.threshold 4096 in\n'
        '/-- The angular rows of the even fields on the rule `P = 612`, width `300`. -/\n'
        'theorem evenAngularRowsSoundWide : AngularRowsSound 150 612 82 300 (2 ^ 99)\n'
        '    (fun κ ↦ (angularT κ : ℝ))\n'
        '    (fun κ ↦ (angularT κ : ℝ) / 2 ^ 62 +\n'
        '      2 * ((4 * (2 * 150) * (2 * 150 + 1) : ℕ) : ℝ) / 2 ^ 82 +\n'
        '      2 * (150 + 1) * (2 ^ angularShift 400 κ - 1) / 2 ^ angularDenExp 150 κ)\n'
        '    thetaWideStored :=\n'
        '  DecayingCoefficients.angularRowsSound_widen evenAngularRowsSound (by norm_num)\n'
        '    (by norm_num) fun _ hκ _ hl ↦ thetaWideStored_eq hκ hl\n\n' + f'end {NS}\n')


def combined():
    for g, chunks in enumerate(GROUPS):
        for h, ks in enumerate([range(10), range(10, 19)]):
            defs = ''.join(
                f'/-- Rows `{8 * c}` to `{8 * c + 7}` of array `{A}` of the combined field `{k}`. -/\n'
                f'def supChunk{k:02d}_{A}_{c:02d} : ℕ :=\n  nat_literal% (supChunkBuild {k} {A} {c})\n\n'
                for k in ks for A in range(3) for c in chunks)
            (DIR / f'CombinedData{g}{h}.lean').write_text(
                HDR + f'public import {P}.FiniteRank.EvenSup.Defs\n'
                'public import CAS.Numerics.NatLiteral\n'
                f'meta import {P}.FiniteRank.EvenSup.Defs\n\n'
                f'/-!\n# Data rows {8 * chunks[0]} to {8 * chunks[-1] + 7} of the combined even fields '
                f'{ks[0]} to {ks[-1]}\n\n'
                'The chunks of eight rows of the combined fields, computed during elaboration.\n-/\n\n'
                '@[expose] public section\n\n' + f'namespace {NS}\n\n' + OPEN + defs + f'end {NS}\n')
    lists = []
    for k in range(19):
        for A in range(3):
            names = [f'supChunk{k:02d}_{A}_{c:02d}' for c in range(NCHUNK)]
            lists.append(f'/-- The chunks of array `{A}` of the combined field `{k}`. -/\n'
                         f'def supChunks{k:02d}_{A} : List ℕ :=\n{wrap_list(names)}\n\n')
    chain = '\n'.join(
        [f'  cond (Nat.beq k {k}) (cond (Nat.beq A 0) supChunks{k:02d}_0 <| cond (Nat.beq A 1) '
         f'supChunks{k:02d}_1\n    supChunks{k:02d}_2) <|' for k in range(18)] +
        ['  cond (Nat.beq A 0) supChunks18_0 <| cond (Nat.beq A 1) supChunks18_1 supChunks18_2'])
    (DIR / 'Combined.lean').write_text(
        HDR + ''.join(f'public import {P}.FiniteRank.EvenSup.CombinedData{g}{h}\n'
                      for g in range(7) for h in range(2)) +
        '\n/-!\n# The data rows of the combined even fields\n\n'
        'Row `m` of array `A` of the combined field `k` is slot `m % 8` of chunk `m / 8`.\n-/\n\n'
        '@[expose] public section\n\n' + f'namespace {NS}\n\n' + OPEN + ''.join(lists) +
        '/-- The chunks of array `A` of the combined field `k`. -/\n'
        f'def supChunks (k A : ℕ) : List ℕ :=\n{chain}\n\n'
        '/-- Row `m` of array `A` of the combined field `k`. -/\n'
        'def supRow (k A m : ℕ) : ℕ := slot (175 * 150) (m % 8) ((supChunks k A).getD (m / 8) 0)\n\n'
        '/-- The radial rows of the combined field `k`. -/\n'
        'def supRad (k m : ℕ) : ℕ := supRow k 0 m\n\n'
        '/-- The polar rows of the combined field `k`. -/\n'
        'def supPol (k m : ℕ) : ℕ := supRow k 1 m\n\n'
        '/-- The swirl rows of the combined field `k`. -/\n'
        'def supSw (k m : ℕ) : ℕ := supRow k 2 m\n\n' + f'end {NS}\n')
    for A in range(3):
        for g, chunks in enumerate(GROUPS):
            m0 = 8 * chunks[0]
            cnt = min(8 * len(chunks), ROWS[A] - m0)
            (DIR / f'CombinedCheck{A}{g}.lean').write_text(
                HDR + f'public import {P}.FiniteRank.EvenSup.Combined\n\n'
                f'/-!\n# The check of rows {m0} to {m0 + cnt - 1} of array {A} of the combined '
                'fields\n\nEvery stored row is the combination of the rows of the fields '
                '(kernel reduction).\n-/\n\n'
                '@[expose] public section\n\n' + f'namespace {NS}\n\n' + OPEN +
                'set_option maxRecDepth 100000 in\n'
                + theorem_doc(
                    f'For all 19 combined fields, stored rows `{m0} ≤ m < {m0 + cnt}` of '
                    f'array `{A}` equal `supCombinedRow`, in 175-bit slots at scale `2^76`.') +
                f'theorem supRows{A}{g}_check : natAll 19 (fun k ↦ natAll {cnt} (fun i ↦\n'
                f'    Nat.beq (supRow k {A} ({m0} + i)) (supCombinedRow k {A} ({m0} + i)))) = true := by\n'
                '  decide +kernel\n\n' + f'end {NS}\n')


def fieldrows():
    imps = ''.join(f'public import {P}.FiniteRank.EvenSup.CombinedCheck{A}{g}\n'
                   for A in range(3) for g in range(7))
    def disp(A, name):
        cases = []
        for g, chunks in enumerate(GROUPS):
            m0 = 8 * chunks[0]
            cnt = min(8 * len(chunks), ROWS[A] - m0)
            cases.append((m0, cnt, g))
        conds = ' ∨ '.join(f'({m0} ≤ m ∧ m < {m0 + cnt})' for (m0, cnt, g) in cases)
        pats = ' | '.join('h' for _ in cases)
        body = '\n'.join(f'  · exact supRow_eq_of_check supRows{A}{g}_check hk h.1 h.2'
                         for (m0, cnt, g) in cases)
        return (theorem_doc(
            f'For `k < 19` and `m < {ROWS[A]}`, the stored '
            f'{["radial", "overwritten polar", "swirl"][A]} row is the coordinate combination '
            f'`supCombinedRow k {A} m`.') + f'theorem {name} {{k m : ℕ}} (hk : k < 19) (hm : m < {ROWS[A]}) :\n'
                f'    supRow k {A} m = supCombinedRow k {A} m := by\n'
                f'  rcases (by omega : {conds}) with {pats}\n' + body + '\n\n')
    import textwrap
    def wrapline(t):
        out = []
        for line in t.split('\n'):
            if len(line) <= 100:
                out.append(line); continue
            ind = len(line) - len(line.lstrip()) + 4
            out.extend(textwrap.wrap(line, 100, subsequent_indent=' ' * ind, break_long_words=False,
                                     break_on_hyphens=False))
        return '\n'.join(out)
    text = (HDR + imps + f'public import {P}.FiniteRank.EvenInteraction.Fields\n\n'
        '/-!\n# The data rows of the combined even fields\n\n'
        'The stored rows of the combined fields are the combinations of the rows of the fields\n'
        '(`supRow_eq_*`), hence `FieldRows` of every combined field (`fieldRows_combinedEvenField`).\n'
        '-/\n\n@[expose] public noncomputable section\n\n' + f'namespace {NS}\n\n' + OPEN +
        'set_option maxRecDepth 100000 in\n'
        + theorem_doc('All entries of the 19 by 19 integer coordinate matrix `supZ` have '
                    'absolute value at most `2^43`.') +
        'theorem supZ_check : natAll 19 (fun k ↦ natAll 19 fun j ↦ decide (|supZ k j| ≤ 2 ^ 43)) =\n'
        '    true := by\n  decide +kernel\n\n'
        + theorem_doc(
            'A passing batch equality check identifies every stored row with its coordinate '
            'combination for `k < 19` and `m0 ≤ m < m0 + cnt`.') +
        'theorem supRow_eq_of_check {A m0 cnt : ℕ} (h : natAll 19 (fun k ↦ natAll cnt (fun i ↦\n'
        '    Nat.beq (supRow k A (m0 + i)) (supCombinedRow k A (m0 + i)))) = true) {k m : ℕ}\n'
        '    (hk : k < 19) (hm0 : m0 ≤ m) (hm : m < m0 + cnt) :\n'
        '    supRow k A m = supCombinedRow k A m := by\n'
        '  have h\' := natAll_spec (natAll_spec h hk) (j := m - m0) (by omega)\n'
        '  rw [show m0 + (m - m0) = m by omega] at h\'\n'
        '  exact Nat.eq_of_beq_eq_true h\'\n\n' +
        disp(0, 'supRow_eq_rad') + disp(1, 'supRow_eq_pol') + disp(2, 'supRow_eq_sw') +
        theorem_doc(
            'The combined even fields have their stored radial, polar and swirl rows at '
            'scale `2^76`, in 175-bit slots with numerator bound `19 * (2^43 * 2^44)`.') +
        'theorem fieldRows_combinedEvenField {k : ℕ} (hk : k < 19) :\n'
        '    FieldRows (combinedEvenField k) (36 + 40) 175 (19 * (2 ^ 43 * 2 ^ 44)) (supRad k) (supPol k)\n'
        '      (supSw k) :=\n'
        '  DecayingCoefficients.fieldRows_combine (fun j ↦ fieldRows j) (Z := supZ k) (z := 40)\n'
        '    (depth := 8) (by norm_num) (by norm_num)\n'
        '    (fun j hj ↦ of_decide_eq_true (natAll_spec (natAll_spec supZ_check hk) hj))\n'
        '    (by norm_num) le_rfl (fun m hm ↦ supRow_eq_rad hk hm) (fun m hm ↦ supRow_eq_pol hk hm)\n'
        '    (fun m hm ↦ supRow_eq_sw hk hm) 22\n\n' + f'end {NS}\n')
    (DIR / 'CombinedFieldRows.lean').write_text(wrapline(text))


MOMENT_EVAL = 'import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.Moments\nopen CAS.Numerics NavierStokes.Nonuniqueness.FiniteRank NavierStokes.Nonuniqueness.FiniteRank.EvenSup NavierStokes.SpectralProfile NavierStokes.SpectralProfile.CompactifiedTrig\n\ndef abL : List (ℕ × ℕ) := [(0, 0), (1, 0), (2, 0), (0, 1), (0, 2)]\n\ndef ceilDiv (x d : ℕ) : ℕ := (x + d - 1) / d\n\ndef evalK (conv convW : Array ℕ) (k : ℕ) : List ℕ := Id.run do\n  let rR := (Array.range 302).map fun m ↦ cond (Nat.blt m 300)\n    (packedRowCombination 840 151 150 (2 ^ 174) (fun l ↦ slot 175 l (supRad k m)) (fun l ↦ conv[l]!))\n    (biasRow 840 151) % 2 ^ (840 * 151)\n  let pR := (Array.range 302).map fun m ↦ cond (Nat.beq m 0) rR[0]!\n    (packedRowCombination 840 151 2 1 (fun _ ↦ 2) fun r ↦ rR[m - 1 + r]!)\n  let rP := (Array.range 302).map fun m ↦ cond (Nat.blt m 301)\n    (packedRowCombination 1136 151 150 (2 ^ 525)\n      (fun l ↦ (signedSlot 175 l (supPol k m) * polarWeight l + 2 ^ 525).toNat) (fun l ↦ convW[l]!))\n    (biasRow 1136 151) % 2 ^ (1136 * 151)\n  let pP := (Array.range 302).map fun m ↦ cond (Nat.beq m 0) rP[0]!\n    (packedRowCombination 1136 151 2 1 (fun _ ↦ 2) fun r ↦ rP[m - 1 + r]!)\n  let pS := (Array.range 302).map fun m ↦ cond (Nat.beq m 0) (supSwW k 0)\n    (packedRowCombination 175 150 2 1 (fun _ ↦ 2) fun r ↦ supSwW k (m - 1 + r))\n  let absR := fun m b ↦ natSum 151 fun t ↦\n    Nat.mul (biasedAbs (slotBias 840) (slot 840 t pR[m]!)) ((2 * t) ^ b)\n  let absP := fun m b ↦ natSum 151 fun t ↦\n    Nat.mul (biasedAbs (slotBias 1136) (slot 1136 t pP[m]!)) ((2 * t) ^ (b + 1))\n  let absS := fun m b ↦ natSum 150 fun l ↦\n    Nat.mul (biasedAbs (slotBias 175) (slot 175 l pS[m]!)) ((2 * l + 1) ^ b)\n  let sP := 4 * polarScale * 2 ^ 676\n  let rad := abL.map fun p ↦ ceilDiv (natSum 302 (fun m ↦ (2 * m + 1) ^ p.1 * absR m p.2) * 2 ^ 30)\n    (2 ^ 677)\n  let p0 := abL.map fun p ↦ ceilDiv (natSum 151 (fun m ↦ (2 * m + 1) ^ p.1 * absP m p.2) * 2 ^ 30) sP\n  let p1 := abL.map fun p ↦ ceilDiv (natSum 151 (fun i ↦ (2 * (151 + i) + 1) ^ p.1 *\n    absP (151 + i) p.2) * 2 ^ 30) sP\n  let sw := abL.map fun p ↦ ceilDiv (natSum 302 (fun m ↦ (2 * m + 1) ^ p.1 * absS m p.2) * 2 ^ 30)\n    (2 ^ 77)\n  return rad ++ p0 ++ p1 ++ sw\n\ndef runAll (ks : List ℕ) : IO Unit := do\n  let conv := (Array.range 150).map momConvRow\n  let convW := conv.map fun x ↦ DecayingCoefficients.widenRow 840 1136 8 151 x\n  for k in ks do\n    IO.println s!"{k} {evalK conv convW k}"\n\n#eval runAll (List.range 19)\n'

SW_GROUPS = [list(range(5 * g, min(5 * g + 5, 19))) for g in range(4)]


def momentEval():
    """Write the Lean script whose output (`k` and twenty bounds per line) feeds `moments`."""
    Path(OPTS['eval-file']).write_text(MOMENT_EVAL)


def moments():
    rows = {}
    for line in Path(OPTS['moments']).read_text().splitlines():
        k, rest = line.split(' ', 1)
        rows[int(k)] = [int(x) for x in rest.strip('[] ').split(',')]
    vals = [x for k in range(19) for x in rows[k]]
    assert len(vals) == 380
    body = wrap_list([str(x) for x in vals])
    (DIR / 'MomentData.lean').write_text(
        HDR + 'public import Mathlib.Data.Nat.Notation\n\n'
        '/-!\n# Bounds of the moments of the combined even fields\n\n'
        'Entry `20 k + 5 c + j` bounds, times `2^30`, the moment `j` of part `c` of the table of\n'
        '`cos β` times the velocity of the combined field `k`: the radial table, the polar table\n'
        'over the rows `m < 151` and `151 ≤ m < 302`, the swirl table.\n-/\n\n'
        '@[expose] public section\n\n' + f'namespace {NS}\n\n'
        '/-- The stored moment bounds. -/\n'
        f'def momBoundList : List ℕ :=\n{body}\n\n' + f'end {NS}\n')
    def check(name, title, thms):
        (DIR / f'{name}.lean').write_text(
            HDR + f'public import {P}.FiniteRank.EvenSup.MomentChecks\n\n'
            f'/-!\n# {title}\n\nKernel reduction of the moment checks.\n-/\n\n'
            '@[expose] public section\n\n' + f'namespace {NS}\n\n' +
            ''.join('set_option maxRecDepth 100000 in\n' + theorem_doc(doc) +
                    f'theorem {t} : {c} = true := by\n'
                    '  decide +kernel\n\n' for t, c, doc in thms) + f'end {NS}\n')
    for k in range(19):
        check(f'MomentRad{k:02d}', f'The radial moments of the combined field {k}',
              [(f'momRadCheck_{k:02d}', f'momRadCheck {k}',
                f'The radial table of combined field `{k}` satisfies its five β/θ moment '
                f'budgets `momBound {k} 0 j / 2^30`.')])
        for h in range(2):
            check(f'MomentPol{k:02d}{h}', f'The polar moments of the combined field {k}, '
                  f'rows {151 * h} to {151 * h + 150}', [(f'momPolCheck_{k:02d}_{h}', f'momPolCheck {k} {h}',
                f'The polar contribution of combined field `{k}` from rows '
                f'`{151 * h} ≤ m < {151 * (h + 1)}` satisfies its five moment budgets '
                f'`momBound {k} {1 + h} j / 2^30`.')])
    for g, ks in enumerate(SW_GROUPS):
        check(f'MomentSw{g}', f'The swirl moments of the combined fields {ks[0]} to {ks[-1]}',
              [(f'momSwCheck_{k:02d}', f'momSwCheck {k}',
                f'The swirl table of combined field `{k}` satisfies its five β/θ moment '
                f'budgets `momBound {k} 3 j / 2^30`.') for k in ks])
    imps = (''.join(f'public import {P}.FiniteRank.EvenSup.MomentRad{k:02d}\n' for k in range(19)) +
            ''.join(f'public import {P}.FiniteRank.EvenSup.MomentPol{k:02d}{h}\n'
                    for k in range(19) for h in range(2)) +
            ''.join(f'public import {P}.FiniteRank.EvenSup.MomentSw{g}\n' for g in range(4)))
    cases = wrap_list([f'⟨momRadCheck_{k:02d}, momPolCheck_{k:02d}_0, momPolCheck_{k:02d}_1, '
                       f'momSwCheck_{k:02d}⟩' for k in range(19)], '    ')
    (DIR / 'MomentJoin.lean').write_text(
        HDR + imps + '\n/-!\n# The moment checks of the combined even fields\n-/\n\n'
        '@[expose] public section\n\n' + f'namespace {NS}\n\n'
        + theorem_doc(
            'All 19 combined fields satisfy the radial, two polar-half and swirl checks for '
            'moments `(0,0)`, `(1,0)`, `(2,0)`, `(0,1)` and `(0,2)` at bound scale `2^30`.') +
        'theorem momChecks_all {k : ℕ} (hk : k < 19) : momChecks k := by\n'
        '  interval_cases k\n  exacts ' + cases.strip() + '\n\n' + f'end {NS}\n')


ROWS_PER_MODULE = 4
ETA_EXP, E_EXP = 16, 22          # eta = 2^-16, factor error E = 2^-22
PI_UP, PI_LO, PI_DEN = 3141593, 3141592, 10 ** 6
GAMMA2 = (159 ** 2, 1000 ** 2)   # pointwise map norm squared


def momQ(rows):
    def q(k, i, j):
        v = rows[k]
        return v[j] if i == 0 else (v[5 + j] + v[10 + j] if i == 1 else v[15 + j])
    A = 2 * sum(q(k, i, 1) ** 2 + q(k, i, 0) * q(k, i, 2) for k in range(19) for i in range(3))
    C = 2 * sum(q(k, i, 3) ** 2 + q(k, i, 0) * q(k, i, 4) for k in range(19) for i in range(3))
    return A, C


def read_moments():
    rows = {}
    for line in Path(OPTS['moments']).read_text().splitlines():
        k, rest = line.split(' ', 1)
        rows[int(k)] = [int(x) for x in rest.strip('[] ').split(',')]
    return rows


def budget_consts(A, C):
    """mN / 2^40 <= 4 pi_lo gamma^2; K, D as in supBudgetOK."""
    mN = (4 * PI_LO * GAMMA2[0] * 2 ** 40) // (PI_DEN * GAMMA2[1])
    K = 8 * PI_DEN ** 2 * 2 ** 60 * 1212 ** 2 * 1224 ** 2
    return mN, K, 2 ** 40 * K


def cell_err(A, C, gap):
    return A * gap ** 2 * 1224 ** 2 + C * 1212 ** 2


def rowDesign():
    """Greedy rows over the float grid of the sum of the squared tables; writes --design."""
    import math
    import numpy as np
    import mpmath
    sys.path.insert(0, str(HERE))
    import trig_tables as tt
    C0 = HERE.parent
    def load(j):
        d = json.loads((C0 / f'FiniteRank/Data/Even/j{j:02d}.json').read_text())
        M, L = d['shape']
        return {k: np.array(d[k], dtype=float).reshape(M, L) / 2.0 ** d['precision'][k]
                for k in ('u1', 'u3')}
    Z = np.array(json.load(open(OPTS['zdesign']))['Zi'], dtype=float) / 2.0 ** 40
    conv = tt.conversion_matrix(150)
    U = [tt.decaying_velocity_tables(load(j)['u1'], load(j)['u3'], conv) for j in range(19)]
    beta = np.arange(607) * math.pi / 1212
    theta = np.arange(613) * math.pi / 1224
    S0 = np.zeros((607, 613))
    for k in range(19):
        for r in range(3):
            S0 += tt.evaluate(tt.add(*[tt.scale(Z[j, k], U[j][r]) for j in range(19)]),
                              beta, theta) ** 2
    s0max = S0.max(1)
    A, C = momQ(read_moments())
    mN, K, D = budget_consts(A, C)
    m = mN / 2 ** 40
    def err(gap):
        return (PI_UP / PI_DEN) ** 2 / 8 * (A * gap ** 2 / 1212 ** 2 + C / 1224 ** 2) / 2 ** 60
    cos2 = np.cos(beta) ** 2
    slack = 2e-5
    pos = [0]
    while pos[-1] < 606:
        p = pos[-1]
        gap = next((g for g in range(606 - p, 0, -1) if max(cos2[p] * s0max[p], cos2[p + g] *
                    s0max[p + g]) + err(g) + slack <= m), None)
        assert gap is not None, p
        pos.append(p + gap)
    mpmath.mp.prec = 200
    cw = [int(mpmath.floor(mpmath.cos(a * mpmath.pi / 1212) * 2 ** 62)) + 3 for a in pos]
    thr = []
    for r in range(len(pos)):
        e = max(cell_err(A, C, pos[c + 1] - pos[c]) for c in (r - 1, r) if 0 <= c < len(pos) - 1)
        num = 2 ** 580 * mN * K - 2 ** 580 * 2 ** 40 * PI_UP ** 2 * e
        t = num // (cw[r] ** 2 * (2 ** ETA_EXP + 1) * D) - 57 * 2 ** 412
        assert t > 0
        thr.append(t // 2 ** 400)
        assert s0max[pos[r]] * (1 + 1e-6) + 1e-12 <= thr[-1] * 2.0 ** 400 / 2.0 ** 440 or \
            thr[-1] > 2 ** 100, (r, pos[r])
    json.dump(dict(pos=pos, thr=thr, A=A, C=C, mN=mN), open(OPTS['design'], 'w'))
    print('rows', len(pos), 'A', A / 2 ** 60, 'C', C / 2 ** 60, 'm', m)


def rows():
    d = json.loads(Path(OPTS['design']).read_text())
    pos, thr = d['pos'], d['thr']
    R = len(pos)
    (DIR / 'SupRowData.lean').write_text(
        HDR + 'public import Mathlib.Data.Nat.Notation\n\n'
        '/-!\n# The rows of the pointwise bound of the combined even fields\n\n'
        f'The `β` rows `supPos r` (`r < {R}`, the nodes `β = supPos r π / 1212`) and the bounds\n'
        '`supThr r` of the sums of the squared values at the nodes of each row, scaled by `2^440`.\n'
        '-/\n\n@[expose] public section\n\n' + f'namespace {NS}\n\n'
        '/-- The stored rows. -/\n'
        f'def supPosList : List ℕ :=\n{wrap_list([str(x) for x in pos])}\n\n'
        '/-- The stored row bounds, in units of `2^400`. -/\n'
        f'def supThrList : List ℕ :=\n{wrap_list([str(x) for x in thr])}\n\n'
        '/-- The row `r`. -/\n'
        'def supPos (r : ℕ) : ℕ := supPosList.getD r 0\n\n'
        '/-- The bound of the row `r`. -/\n'
        'def supThr (r : ℕ) : ℕ := supThrList.getD r 0 * 2 ^ 400\n\n' + f'end {NS}\n')
    groups = [list(range(i, min(i + ROWS_PER_MODULE, R))) for i in range(0, R, ROWS_PER_MODULE)]
    for n, rs in enumerate(groups):
        (DIR / f'SupRows{n:02d}.lean').write_text(
            HDR + f'public import {P}.FiniteRank.EvenSup.RowCheck\n'
            f'public import {P}.FiniteRank.EvenSup.SupRowData\n\n'
            f'/-!\n# The rows {rs[0]} to {rs[-1]} of the pointwise bound\n\n'
            'Kernel reduction of the row checks.\n-/\n\n'
            '@[expose] public section\n\n' + f'namespace {NS}\n\n' +
            ''.join('set_option maxRecDepth 100000 in\n' + theorem_doc(
                        f'At β row `supPos {r}`, the sum of the 57 squared stored factor '
                        f'values at every θ node `b ≤ 612` is at most `supThr {r}`; the '
                        f'factor integers are at scale `2^220`.') +
                    f'theorem supRowCheck_{r:03d} :\n'
                    f'    supRowCheck (supPos {r}) 1 (supThr {r}) = true := by\n'
                    '  decide +kernel\n\n' for r in rs) + f'end {NS}\n')
    imps = ''.join(f'public import {P}.FiniteRank.EvenSup.SupRows{n:02d}\n'
                   for n in range(len(groups)))
    names = wrap_list([f'supRowCheck_{r:03d}' for r in range(R)], '    ')
    (DIR / 'SupRowJoin.lean').write_text(
        HDR + imps + '\n/-!\n# The row checks of the pointwise bound\n-/\n\n'
        '@[expose] public section\n\n' + f'namespace {NS}\n\n'
        + theorem_doc(
            f'All {R} stored β rows satisfy the bound `supThr r` on the sum of 57 squared '
            f'factor integers at every θ node, with factor scale `2^220`.') +
        f'theorem supRowCheck_all {{r : ℕ}} (hr : r < {R}) :\n'
        '    supRowCheck (supPos r) 1 (supThr r) = true := by\n'
        '  interval_cases r\n  exacts ' + names.strip() + '\n\n' + f'end {NS}\n')


if __name__ == '__main__':
    DIR.mkdir(parents=True, exist_ok=True)
    OPTS = dict(a[2:].split('=', 1) for a in sys.argv[1:] if a.startswith('--'))
    for stage in sys.argv[1:]:
        if not stage.startswith('--'):
            globals()[stage]()
