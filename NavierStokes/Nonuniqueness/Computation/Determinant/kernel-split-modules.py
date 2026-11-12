#!/usr/bin/env python3
"""Split the large determinant certificate checks into modules within the kernel limits.

Each split certificate keeps its theorem, statement and module; its stored literals move to a
`<Name>Data` module and its finite check to `<Name>Part<k>` modules over ranges of the index, one
kernel declaration per index (or per small batch), so that every module stays under about 40 s and
8 GB in the kernel profile. The theorem in `<Name>` collects the ranges by cases. The sine-weight
ranges of the `β` nodes are joined from four sub-ranges with `rangeAll_append`. Measured in the
kernel profile with one thread before the split: ResidualFamilySums 365 s / 12.5 GB (19 s per
family), ResidualProfileSums 163 s / 7.2 GB, BetaSinWeight{Lower,Upper}Part<k> 122 s / 3.9 GB. The
weighted columns and the field budgets of the stored odd fields are those of the zero family,
written by `../Shifted/residual-modules.py --tag Zero`.
Usage: kernel-split-modules.py [--write]; without --write the files on disk are compared.
"""
import argparse
import sys
import textwrap
from pathlib import Path

HERE = Path(__file__).resolve().parent
CERT = HERE.parent.parent / 'Determinant' / 'Certificates'
PKG = 'NavierStokes.Nonuniqueness.Determinant'
NS = 'NavierStokes.Nonuniqueness.Determinant'
HEADER = """/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module
"""
GEN = 'Written by `Computation/Determinant/kernel-split-modules.py`.'


def theorem_doc(text):
    """Wrap a declaration docstring without splitting inline code."""
    parts = text.split('`')
    for i in range(1, len(parts), 2):
        parts[i] = parts[i].replace(' ', '\u00a0')
    text = '`'.join(parts)
    return textwrap.fill(f'/-- {text} -/', 100, break_long_words=False,
                         break_on_hyphens=False).replace('\u00a0', ' ') + '\n'


def ranges(n, size):
    return [(lo, min(lo + size, n)) for lo in range(0, n, size)]


def wrap(doc):
    """Rewrap each paragraph of a docstring to lines of at most 100 characters."""
    paras = doc.split('\n\n')
    out = []
    for p in paras:
        if p.startswith('# '):
            out.append(p)
        else:
            out.append(textwrap.fill(' '.join(p.split()), 100, break_long_words=False,
                                     break_on_hyphens=False))
    return '\n\n'.join(out)


def span(unit, lo, hi):
    if hi - lo == 1:
        return f'{unit} {lo}'
    if hi - lo == 2:
        return f'{unit}s {lo} and {hi - 1}'
    return f'{unit}s {lo} to {hi - 1}'


def module(imports, doc, body, opens=False):
    imports = [i if len(i) <= 100 else i.replace(' PDE.', '\n  PDE.', 1) for i in imports]
    imp = '\n'.join(imports)
    doc = wrap(doc)
    op = '\nopen CAS.Numerics\n' if opens else ''
    return f"""{HEADER}
{imp}

/-!
{doc}
-/

@[expose] public section

namespace {NS}
{op}
{body}
end {NS}
"""


def fin_split(name, upstream, title, data_doc, defs, thm, var, n, pred, parts, batch,
              unit, result_doc, opens=False):
    """Split `thm : ∀ var : Fin n, pred`, with `result_doc(lo, hi)` describing each range's
    mathematical contract and `defs` supplying the stored literals."""
    out = {}
    out[f'{name}Data'] = module(
        [f'public import {upstream}', 'public import CAS.Numerics.NatLiteral',
         f'meta import {upstream}'],
        f'# {title}: the stored literals\n\n{data_doc} The checks are in `{name}Part*` and '
        f'are collected in `{name}`.\n{GEN}', defs, opens)
    data = f'{PKG}.Certificates.{name}Data'
    for k, (lo, hi) in enumerate(parts):
        out[f'{name}Part{k}'] = module(
            [f'public import {data}', 'public import CAS.Numerics.Tactic',
             f'meta import {data}'],
            f'# {title}, {span(unit, lo, hi)}\n\nThe check of the stored literals in this range, '
            f'with `cega [fast]`.\n{GEN}',
            theorem_doc(result_doc(lo, hi)) +
            f'theorem {thm}_part{k} : ∀ {var} : Fin {n}, {lo} ≤ {var}.val → {var}.val < {hi} →\n'
            f'    {pred} := by\n  cega [fast, batch := {batch}]\n', opens)
    cases = []
    for k, (lo, hi) in enumerate(parts[:-1]):
        cases.append(f'  by_cases h{k} : {var}.val < {hi}\n'
                     f'  · exact {thm}_part{k} {var} (by omega) h{k}')
    cases.append(f'  · exact {thm}_part{len(parts) - 1} {var} (by omega) (by omega)')
    imports = [f'public import {PKG}.Certificates.{name}Part{k}' for k in range(len(parts))]
    out[name] = module(
        imports,
        f'# {title}\n\n{data_doc} The kernel checks them in {len(parts)} ranges of {unit}s '
        f'(`{name}Part*`).\n{GEN}',
        theorem_doc(result_doc(0, n)) +
        f'theorem {thm} : ∀ {var} : Fin {n}, {pred} := by\n  intro {var}\n' + '\n'.join(cases)
        + '\n', opens)
    return out


SUMS = f'{PKG}.ResidualMagnitudeSums'


def family_sums():
    def result_doc(lo, hi):
        return (f'For families `{lo} ≤ F < {hi}` and angular indices `l < 150`, slots '
                '`150 * F + l` of `resFamAbsLit` and `resFamNnzLit` store the absolute sums of '
                'the rounded coefficient integers at scale `2^52` and the counts of nonzero '
                'numerators, in 128 and 16 bits respectively.')
    return fin_split(
        'ResidualFamilySums', SUMS, 'The absolute sums and the counts of the stored family rows',
        'The sums of the absolute rounded integers of the 18 stored families (`resFamAbsLit`) and '
        'the\ncounts of their nonzero numerators (`resFamNnzLit`), computed during elaboration, '
        'and their check\nagainst the stored rows and the numerators, family by family, with '
        '`cega [fast]`.',
        '/-- The sums of the absolute rounded integers of the family rows, slot `150 F + l`. -/\n'
        'def resFamAbsLit : ℕ := nat_literal% resFamAbsPack\n\n'
        '/-- The counts of the nonzero numerators of the family rows, slot `150 F + l`. -/\n'
        'def resFamNnzLit : ℕ := nat_literal% resFamNnzPack\n',
        'resFamLit_check', 'F', 18, 'resFamCheck resFamAbsLit resFamNnzLit F = true',
        ranges(18, 2), 1, 'family', result_doc)


def profile_sums():
    name = 'ResidualProfileSums'
    title = 'The weighted absolute columns of the profile data'
    doc = ('The weighted absolute columns of the three profile data sources, computed during '
           'elaboration\n(`resProfLit`), and their check against the stored rows, source by '
           'source, with `cega [fast]`.')
    out = {}
    out[f'{name}Data'] = module(
        [f'public import {SUMS}', 'public import CAS.Numerics.NatLiteral',
         f'meta import {SUMS}'],
        f'# {title}: the stored literal\n\n{doc} The checks are in `{name}Part*` and are '
        f'collected in `{name}`.\n{GEN}',
        '/-- The weighted absolute columns of the profile data sources. -/\n'
        'def resProfLit : ℕ := nat_literal% resProfPack\n')
    data = f'{PKG}.Certificates.{name}Data'
    parts = [(s, lo, hi) for s in range(3) for lo, hi in ranges(300, 150)]
    slot = lambda s: (f'Nat.beq (slot 256 (300 * {s} + t) resProfLit) '
                      f'(resProfColSum {s} (t / 2) (t % 2)) = true')
    for k, (s, lo, hi) in enumerate(parts):
        out[f'{name}Part{k}'] = module(
            [f'public import {data}', 'public import CAS.Numerics.Tactic',
             f'meta import {data}'],
            f'# {title}, source {s}, slots {lo} to {hi - 1}\n\nThe check of the stored literal in '
            f'this range, with `cega [fast]`.\n{GEN}',
            theorem_doc(
                f'For profile source `{s}` and `{lo} ≤ t < {hi}`, the 256-bit slot '
                f'`300 * {s} + t` of `resProfLit` stores the weighted absolute sum of the '
                f'coefficient integers at scale `2^136` in column `t / 2`; the weights are '
                f'`1` for even `t` and `2m + 1` for odd `t`.') +
            f'theorem resProfLit_check_part{k} : ∀ t : Fin 300, {lo} ≤ t.val → t.val < {hi} →\n'
            f'    {slot(s)} := by\n  cega [fast, batch := 10]\n', True)
    cases = []
    for s in range(3):
        ks = [k for k, p in enumerate(parts) if p[0] == s]
        hi0 = parts[ks[0]][2]
        cases.append(f'    · by_cases h : t < {hi0}\n'
                     f'      · exact resProfLit_check_part{ks[0]} ⟨t, ht⟩ (Nat.zero_le t) h\n'
                     f'      · exact resProfLit_check_part{ks[1]} ⟨t, ht⟩ (Nat.le_of_not_lt h) ht')
    body = ('private theorem natAll_of_forall {n : ℕ} {p : ℕ → Bool} (h : ∀ j < n, p j = true) :\n'
            '    natAll n p = true := by\n'
            '  induction n with\n'
            '  | zero => rfl\n'
            '  | succ n ih =>\n'
            '    change (p n && natAll n p) = true\n'
            '    rw [Bool.and_eq_true]\n'
            '    exact ⟨h n (Nat.lt_succ_self n), ih fun j hj ↦ h j (Nat.lt_succ_of_lt hj)⟩\n\n'
            + theorem_doc(
                'For each of the three profile sources, slots `300 * src + 2 * l + j` of '
                '`resProfLit` store the weighted absolute sums of coefficient integers at scale '
                '`2^136` in 256 bits, for `l < 150` and `j < 2`, with weights `1` and `2m + 1` for '
                '`j = 0` and `j = 1`, respectively.') +
            'theorem resProfLit_check : ∀ src : Fin 3, resProfCheck resProfLit src = true := by\n'
            '  intro src\n'
            '  have key : ∀ s < 3, ∀ t < 300,\n'
            '      Nat.beq (slot 256 (300 * s + t) resProfLit) (resProfColSum s (t / 2) (t % 2)) = '
            'true := by\n'
            '    intro s hs t ht\n'
            '    interval_cases s\n' + '\n'.join(cases) + '\n'
            '  unfold resProfCheck\n'
            '  exact natAll_of_forall fun t ht ↦ key src src.isLt t ht\n')
    imports = [f'public import {PKG}.Certificates.{name}Part{k}' for k in range(len(parts))]
    out[name] = module(imports, f'# {title}\n\n{doc} The kernel checks each source in two ranges '
                       f'of slots (`{name}Part*`).\n{GEN}', body, True)
    return out


def beta_weights():
    out = {}
    lower = ('betaWeightLower n = sinWeightLower 1806 100 betaCosWord n ∧\n'
             '      0 < betaWeightLower n')
    upper = 'betaWeightUpper n = sinWeightUpper 1806 100 betaCosWord n'
    for side, word, pred, extra in [('Lower', 'lower', lower, ' and is\npositive'),
                                    ('Upper', 'upper', upper, '')]:
        for k, (start, count) in enumerate([(0, 603), (603, 602), (1205, 602)]):
            name = f'BetaSinWeight{side}Part{k}'
            thm = f'betaWeight{side}_range{k}'
            subs = []
            q, r = divmod(count, 4)
            lo = start
            for t in range(4):
                c = q + (1 if t < r else 0)
                subs.append((lo, c))
                lo += c
            def result_doc(lo, count):
                positive = ' and are positive' if side == 'Lower' else ''
                return theorem_doc(
                    f'For nodes `{lo} ≤ n < {lo + count}`, the stored {word} sine-weight '
                    f'numerators `betaWeight{side} n`, with denominator `1806 * 2^100`, equal '
                    f'`sinWeight{side} 1806 100 betaCosWord n`{positive}.')
            for t, (lo, c) in enumerate(subs):
                out[f'{name}Sub{t}'] = module(
                    [f'public import {PKG}.BetaSinWeightData',
                     'public import CAS.Numerics.Tactic',
                     f'meta import {PKG}.BetaSinWeightData'],
                    f'# The stored {word} sine-weight bounds at the `β` nodes {lo} to {lo + c - 1}'
                    f'\n\nEach stored {word} bound in this range equals its definition from the '
                    f'stored cosines{extra}, checked\nwith `cega [fast]`.\n{GEN}',
                    result_doc(lo, c) +
                    f'theorem {thm}_sub{t} :\n    RangeAll (fun n : Fin 1807 ↦ {pred})\n'
                    f'      {lo} {c} := by\n  unfold RangeAll\n  cega [fast, batch := 16]\n', True)
            body = (result_doc(start, count) +
                    f'theorem {thm} :\n    RangeAll (fun n : Fin 1807 ↦ {pred})\n'
                    f'      {start} {count} := by\n'
                    f'  have h01 := rangeAll_append {thm}_sub0 {thm}_sub1\n'
                    f'  have h23 := rangeAll_append {thm}_sub2 {thm}_sub3\n'
                    f'  exact rangeAll_append h01 h23\n')
            out[name] = module(
                [f'public import {PKG}.Certificates.{name}Sub{t}' for t in range(4)],
                f'# The stored {word} sine-weight bounds at the `β` nodes {start} to '
                f'{start + count - 1}\n\nEach stored {word} bound in this range equals its '
                f'definition from the stored cosines{extra}, checked\nwith `cega [fast]` in four '
                f'sub-ranges (`{name}Sub*`).\n{GEN}', body, True)
    return out


def outputs():
    out = {}
    for part in (family_sums(), profile_sums(), beta_weights()):
        out |= part
    return {CERT / f'{k}.lean': v for k, v in out.items()}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--write', action='store_true')
    a = ap.parse_args()
    bad = 0
    for path, text in outputs().items():
        if a.write:
            path.write_text(text)
        elif not path.exists() or path.read_text() != text:
            print(f'differs: {path.relative_to(CERT.parent.parent)}')
            bad += 1
    print(f'{len(outputs())} modules' + (' written' if a.write else f', {bad} differ'))
    sys.exit(1 if bad and not a.write else 0)


if __name__ == '__main__':
    main()
