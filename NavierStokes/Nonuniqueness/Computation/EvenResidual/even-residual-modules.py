#!/usr/bin/env python3
"""Lean modules of the even residual kernel (the residual Gram field of the even fields).

The program is `EvenResidual/Kernel.lean` and `EvenResidual/KernelRows.lean`, its instance
`EvenResidual/Instance.lean`. This script writes the stored rows and the checks:

  EvenResidual/Data/Family<g>.lean            the 150 packed rows `evenFamRow g l`, g < 6, their
                                              list and sum, computed during elaboration;
  EvenResidual/Certificates/Family<g>Part<k>  the kernel compares the stored rows with their
                                              definition and bounds every entry by 2^70;
  EvenResidual/Certificates/FamilyRows.lean   the rows by index;
  EvenResidual/Data/Rows<s>Part<k>.lean       the data rows `evenDataFast s m`, s < 4;
  EvenResidual/Data/PRows<c>Part<k>.lean      the rows `evenPDataFast c m` of the table;
  EvenResidual/Data/Lists.lean                the seven data lists from the last row, and sums;
  EvenResidual/Certificates/Rows<s>.lean      the stored data rows of source s are their
                                              definition, entries at most 2^44, and the sums;
  EvenResidual/Certificates/Nodes/Nodes<k>    the node checks, twenty-five nodes per module, with
                                              the packed values precomputed (`precomputed%`; written
                                              through `mark` of scripts/precomputed.py, with the
                                              size and hash of their data files);
  EvenResidual/Certificates/Shards<g>.lean    fifty nodes in one statement;
  EvenResidual/NodesStored.lean               every node.

Without --write the script compares the files on disk with the generated text.
"""
import argparse, importlib.util, sys
from pathlib import Path
_spec = importlib.util.spec_from_file_location(
    'precomputed', Path(__file__).resolve().parents[4] / 'scripts' / 'precomputed.py')
precomputed = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(precomputed)

HERE = Path(__file__).resolve().parent
EV = HERE.parent.parent / 'EvenResidual'
NS = 'NavierStokes.Nonuniqueness.EvenResidual'
PKG = 'NavierStokes.Nonuniqueness.EvenResidual'
HEADER = """/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/
module
"""
GEN = '`Computation/EvenResidual/even-residual-modules.py`'
L, NFAM = 150, 6
FAM_PARTS = [0, 75, 150]
FAMNAME = ['μ times the scalar rows', 'μ times the polar rows over -2μ',
           'the angular Laplacian rows of the swirl', 'the pressure rows',
           'the pressure derivative rows', 'the polar rows of the table']
FAMLEN = [301, 301, 300, 301, 301, 301]
NROWS = [300, 301, 300, 300, 301, 301, 301]
SRCNAME = ['the radial coefficients', 'the doubled polar stencil', 'the swirl coefficients',
           'the paper pressure', 'the radial component of the table',
           'the polar component of the table', 'the swirl component of the table']
CERTSRCNAME = ['the radial coefficients', 'the doubled polar stencil', 'the swirl coefficients',
               'the negated pressure coefficients', 'the radial rows of the subtracted table',
               'the polar rows of the subtracted table', 'the swirl rows of the subtracted table']
ROW_PARTS = {300: [0, 100, 200, 300], 301: [0, 101, 201, 301]}
NODES, NODES_PER_MODULE, SHARD_MODULES = 1807, 25, 2
SHARD_NODES = NODES_PER_MODULE * SHARD_MODULES
NSHARDS = (NODES + SHARD_NODES - 1) // SHARD_NODES


def para(text):
    words, lines, cur = text.split(' '), [], ''
    for w in words:
        if cur and len(cur) + 1 + len(w) > 100:
            lines.append(cur); cur = w
        else:
            cur = (cur + ' ' + w) if cur else w
    lines.append(cur)
    return '\n'.join(lines)


def theorem_doc(text):
    """Wrap a declaration docstring within 100 columns without splitting inline code."""
    parts = text.split('`')
    for i in range(1, len(parts), 2):
        parts[i] = parts[i].replace(' ', '\u00a0')
    text = '`'.join(parts)
    return para(f'/-- {text} -/').replace('\u00a0', ' ') + '\n'


def wrap_items(items, indent):
    lines, cur = [], ''
    for i, it in enumerate(items):
        piece = it + (',' if i < len(items) - 1 else '')
        if cur and len(indent) + len(cur) + 1 + len(piece) > 99:
            lines.append(cur); cur = piece
        else:
            cur = (cur + ' ' + piece) if cur else piece
    lines.append(cur)
    return ('\n' + indent).join(lines)


def module(imports, title, doc, body, async_off=True):
    return HEADER + '\n' + imports + f"""

/-!
# {title}

{para(doc)}
-/

@[expose] public section
""" + ('\nset_option Elab.async false\n' if async_off else '') + f"""
namespace {NS}

open CAS.Numerics

{body}

end {NS}
"""


def family_data(g):
    defs = '\n\n'.join(f'/-- Stored row `{l}` of the even family `{g}`. -/\ndef evFam{g}_{l} : ℕ :=\n'
                       f'  nat_literal_priv% (evenFamRow {g} {l})' for l in range(L))
    items = wrap_items([f'evFam{g}_{l}' for l in range(L)], '    ')
    body = f"""{defs}

/-- The stored rows of the even family `{g}` from the first. -/
def evFamList{g} : List ℕ :=
  [{items}]

/-- The sum of the stored rows of the even family `{g}`. -/
def evFamSum{g} : ℕ :=
  nat_literal_priv% (listRowSum evFamList{g})"""
    imps = (f'public import CAS.Numerics.NatLiteralPrivate\nimport {PKG}.Families\n'
            f'import CAS.Numerics.PackedListComb\nmeta import {PKG}.Families\n'
            f'meta import CAS.Numerics.PackedListComb')
    return module(imps, f'Stored angular rows of the even residual kernel, family {g}',
                  f'The {L} packed rows `evenFamRow {g} l`, `l < {L}`, of the even family `{g}` '
                  f'({FAMNAME[g]}), computed during elaboration, their list from the first and its '
                  f'sum. Written by {GEN}.', body)


def family_cert(g, k):
    lo, hi = FAM_PARTS[k], FAM_PARTS[k + 1]
    thms = '\n\n'.join(
        theorem_doc(f'Stored angular row `{l}` of even family `{g}` ({FAMNAME[g]}) agrees with '
                    f'`evenFamRow {g} {l}`; its {FAMLEN[g] + 1} signed slots of 160 bits have '
                    f'absolute value at most `2^70`.') +
        f'theorem evFam{g}_{l}_check :\n    evFam{g}_{l} = evenFamRow {g} {l} ∧ '
        f'signedGuardCheck 160 71 {FAMLEN[g] + 1} evFam{g}_{l} = true := by\n  decide +kernel'
        for l in range(lo, hi))
    if k == len(FAM_PARTS) - 2:
        thms += ('\n\n' + theorem_doc(
            f'The stored sum of even family `{g}` ({FAMNAME[g]}) is the sum of the packed rows '
            f'in `evFamList{g}`.') +
                 f'theorem evFamSum{g}_check : evFamSum{g} = listRowSum evFamList{g} := by\n'
                 f'  decide +kernel')
    imps = (f'public import {PKG}.Data.Family{g}\npublic import {PKG}.Families\n'
            f'public import CAS.Numerics.PackedListComb')
    return module(imps, f'The stored angular rows of the even family {g}, indices {lo} to {hi - 1}',
                  f'Every stored row of the even family `{g}` in this range is its packed definition '
                  f'and every entry is at most `2 ^ 70` in absolute value'
                  f'{", and the stored sum is the sum of the rows" if k == 1 else ""}. '
                  f'Written by {GEN}.', thms)


def family_rows():
    imps = '\n'.join(f'public import {PKG}.Certificates.Family{g}Part{k}' for g in range(NFAM)
                     for k in range(len(FAM_PARTS) - 1)) + '\nimport Mathlib.Tactic.IntervalCases'
    thms = []
    for g in range(NFAM):
        cases = '\n'.join(f'  · exact evFam{g}_{l}_check' for l in range(L))
        thms.append(theorem_doc(
            f'For `l < {L}`, entry `l` of even family `{g}` ({FAMNAME[g]}) agrees with '
            f'`evenFamRow {g} l`; its {FAMLEN[g] + 1} signed slots of 160 bits have absolute '
            f'value at most `2^70`.') + f"""theorem evFamList{g}_getD {{l : ℕ}} (hl : l < {L}) :
    evFamList{g}.getD l 0 = evenFamRow {g} l ∧
      signedGuardCheck 160 71 {FAMLEN[g] + 1} (evFamList{g}.getD l 0) = true := by
  interval_cases l
{cases}""")
    return module(imps, 'The stored angular rows of the even families by index',
                  f'For every even family `g < {NFAM}` and index `l < {L}`, the stored row `l` of the '
                  f'list of the family is `evenFamRow g l` and every entry is at most `2 ^ 70` in '
                  f'absolute value. Written by {GEN}.', '\n\n'.join(thms), async_off=False)


def row_name(s, m):
    return f'evRow{s}_{m}' if s < 4 else f'evPRow{s - 4}_{m}'


def row_def(s, m):
    return f'evenDataFast {s} {m}' if s < 4 else f'evenPDataFast {s - 4} {m}'


def rows_data(s, k):
    parts = ROW_PARTS[NROWS[s]]
    lo, hi = parts[k], parts[k + 1]
    defs = '\n\n'.join(f'/-- Stored data row `{m}` of the source `{s}`. -/\ndef {row_name(s, m)} : ℕ :=\n'
                       f'  nat_literal_priv% ({row_def(s, m)})' for m in range(lo, hi))
    imps = (f'public import CAS.Numerics.NatLiteralPrivate\nimport {PKG}.DataRows\n'
            f'meta import {PKG}.DataRows')
    name = f'Rows{s}Part{k}' if s < 4 else f'PRows{s - 4}Part{k}'
    return name, module(imps, f'Stored data rows of the even residual kernel, source {s}, rows {lo} '
                        f'to {hi - 1}',
                        f'The packed data rows `{row_def(s, "m")}`, `{lo} ≤ m < {hi}`, '
                        f'({SRCNAME[s]} of the 19 stored even fields, slot `150 a + l` of 128 bits), '
                        f'computed during elaboration. Written by {GEN}.', defs)


def lists():
    imps = []
    for s in range(7):
        parts = ROW_PARTS[NROWS[s]]
        for k in range(len(parts) - 1):
            imps.append(f'public import {PKG}.Data.' +
                        (f'Rows{s}Part{k}' if s < 4 else f'PRows{s - 4}Part{k}'))
    # the sums evaluate the stored rows, so their modules are also imported for compiled code
    imps = '\n'.join(imps + [i.replace('public import', 'meta import') for i in imps]) + (
        '\nimport CAS.Numerics.PackedListComb\n'
        'meta import CAS.Numerics.PackedListComb')
    body = []
    for s in range(7):
        items = wrap_items([row_name(s, m) for m in reversed(range(NROWS[s]))], '    ')
        body.append(f"""/-- The data rows of the source `{s}` ({SRCNAME[s]}) from the last. -/
def evData{s} : List ℕ :=
  [{items}]

/-- The sum of the data rows of the source `{s}`. -/
def evDataSum{s} : ℕ :=
  nat_literal_priv% (listRowSum evData{s})""")
    return module(imps, 'The data rows of the even residual kernel as lists',
                  f'The stored data rows of the seven sources, each list from the last row, and their '
                  f'sums computed during elaboration. Written by {GEN}.', '\n\n'.join(body))


def rows_cert(s):
    n = NROWS[s]
    f = f'(evenDataFast {s})' if s < 4 else f'(evenPDataFast {s - 4})'
    thms = '\n\n'.join(
        theorem_doc(f'Rows `{lo} ≤ m < {min(lo + 100, n)}` of {CERTSRCNAME[s]}, read from the '
                    f'reversed stored list, agree with `{row_def(s, "m")}`; all 2850 signed '
                    f'slots of 128 bits in each row have absolute value at most `2^44`.') +
        f'theorem evData{s}_check{k} :\n    listCheckFrom {f} evDataGuard {lo}\n'
        f'      ((evData{s}.reverse.drop {lo}).take {min(100, n - lo)}) = true := by\n'
        f'  decide +kernel' for k, lo in enumerate(range(0, n, 100)))
    thms += ('\n\n' + theorem_doc(
        f'The stored sum of {CERTSRCNAME[s]} is the sum of the packed rows in `evData{s}`.') +
             f'theorem evDataSum{s}_check : evDataSum{s} = listRowSum evData{s} := by\n'
             f'  decide +kernel\n\n' + theorem_doc(
                 f'The stored list of {CERTSRCNAME[s]} contains {n} rows.') +
             f'theorem evData{s}_length : evData{s}.length = {n} := by\n'
             f'  decide +kernel')
    imps = (f'public import {PKG}.Data.Lists\npublic import {PKG}.DataRows\n'
            f'public import CAS.Numerics.PackedListComb')
    return module(imps, f'The stored data rows of the source {s}',
                  f'The data list of the source `{s}` ({SRCNAME[s]}), read from its first row, is '
                  f'the packed definition row by row with every entry at most `2 ^ 44` in absolute '
                  f'value (one check per hundred rows, `listCheckFrom`), and the stored sum is the '
                  f'sum of the list. Written by {GEN}.', thms)


def node_stmt(j, lit, indent):
    return (f'evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v {j})\n'
            f'{indent}  (fun v ↦ evenKernel.profStage1 v {j}) {j} {lit} = true')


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
        check_doc = theorem_doc(
            f'At `β = {j}π/3612`, the stored values `evNode{j}` equal the packed even node values; '
            f'the coefficient bounds and the profile series and field guards, including the '
            f'rounded residual rows, hold.')
        parts.append(f"""/-- The packed values at the node `{j}`. -/
def evNode{j} : ℕ :=
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v {j})
    (fun v ↦ evenKernel.profStage1 v {j}) {j})

{check_doc}theorem evNode{j}_check :
    {node_stmt(j, f'evNode{j}', '    ')} := by
  decide +kernel""")
    imps = (f'public import {PKG}.Instance\npublic import CAS.Numerics.NatLiteral\n'
            f'meta import {PKG}.Instance')
    text = module(imps, f'The even residual pairings at the nodes {lo} to {hi - 1}',
                  f'For every node `j` of this range, `evNode j` stores the packed pairings of the 19 '
                  f'stored even fields, each with itself, and the squared norms of their rounded '
                  f'rows at `β = jπ/3612` (computed beforehand by the compiled code of '
                  f'`evNodePack` and read from its data file by `precomputed%`), and the kernel '
                  f'checks '
                  f'`evNodeCheck` with it: the bounds of the node constants, the guards of the scalars, '
                  f'of the series and of the rounded residual rows, and the packed values equal to '
                  f'the stored value. Written by {GEN}.', '\n\n'.join(parts))
    return keep_meta(precomputed.mark(text, f'{PKG}.Certificates.Nodes.Nodes{k}'), PRECOMPUTED_WHY)


def if_tree(var, leaves, indent):
    def go(lo, hi, ind):
        if hi - lo == 1:
            return f'{ind}{leaves[lo]}'
        mid = (lo + hi) // 2
        return (f'{ind}if {var} < {mid} then\n' + go(lo, mid, ind + '  ') + f'\n{ind}else\n' +
                go(mid, hi, ind + '  '))
    return go(0, len(leaves), indent)


def node_shard(g):
    lo, hi = SHARD_NODES * g, min(NODES, SHARD_NODES * (g + 1))
    mods = range(SHARD_MODULES * g, (hi + NODES_PER_MODULE - 1) // NODES_PER_MODULE)
    imps = '\n'.join(f'public import {PKG}.Certificates.Nodes.Nodes{k}' for k in mods)
    imps += '\nimport Mathlib.Tactic.IntervalCases'
    tree = if_tree('i', [f'evNode{j}' for j in range(lo, hi)], '  ')
    cases = '\n'.join(f'  · exact evNode{j}_check' for j in range(lo, hi))
    check_doc = theorem_doc(
        f'For `i < {hi - lo}`, the stored values of node `{lo} + i` pass the even residual node '
        f'check: the coefficient bounds and the profile series and field guards hold, and the '
        f'packed node values equal `evNodeLitG{g} i`.')
    body = f"""/-- The stored packed pairings of the node `{lo} + i`. -/
def evNodeLitG{g} (i : ℕ) : ℕ :=
{tree}

{check_doc}theorem evShard{g}_check {{i : ℕ}} (hi : i < {hi - lo}) :
    {node_stmt(f'({lo} + i)', f'(evNodeLitG{g} i)', '    ')} := by
  interval_cases i
{cases}"""
    return module(imps, f'The even residual node checks, nodes {lo} to {hi - 1}',
                  f'The stored packed pairings of the node `{lo} + i` (`evNodeLitG{g} i`) and the '
                  f'checks of the nodes {lo} to {hi - 1} in one statement. Written by {GEN}.', body,
                  async_off=False)


def nodes_stored():
    imps = '\n'.join(f'public import {PKG}.Certificates.Shards{g}' for g in range(NSHARDS))
    imps += '\nimport Mathlib.Tactic.IntervalCases'
    arms = '\n'.join(f'  | {g} => evNodeLitG{g} (j % {SHARD_NODES})' for g in range(NSHARDS - 1))
    arms += f'\n  | _ => evNodeLitG{NSHARDS - 1} (j % {SHARD_NODES})'
    cases = []
    for g in range(NSHARDS):
        n = min(NODES, SHARD_NODES * (g + 1)) - SHARD_NODES * g
        cases.append(f'  · have := evShard{g}_check (show j % {SHARD_NODES} < {n} by omega)\n'
                     f'    rwa [show {SHARD_NODES * g} + j % {SHARD_NODES} = j by omega] at this')
    check_doc = theorem_doc(
        f'For `j < {NODES}`, the stored values `evNodeLitN j` pass the even residual node check: '
        f'the coefficient bounds and the profile series and field guards hold, and the packed '
        f'node values equal the stored values.')
    body = f"""/-- The stored packed pairings of the node `j`. -/
def evNodeLitN (j : ℕ) : ℕ :=
  match j / {SHARD_NODES} with
{arms}

{check_doc}theorem evNode_check {{j : ℕ}} (hj : j < {NODES}) :
    {node_stmt('j', '(evNodeLitN j)', '    ')} := by
  unfold evNodeLitN
  have hg : j / {SHARD_NODES} < {NSHARDS} := by omega
  interval_cases hq : j / {SHARD_NODES}
{chr(10).join(cases)}"""
    return module(imps, 'The even residual node checks',
                  f'The stored packed pairings of the node `j < {NODES}` (`evNodeLitN j`) and the '
                  f'check of every node (`evNode_check`). Written by {GEN}.', body, async_off=False)


def files(nodes=True):
    out = {}
    for g in range(NFAM):
        out[EV / 'Data' / f'Family{g}.lean'] = family_data(g)
        for k in range(len(FAM_PARTS) - 1):
            out[EV / 'Certificates' / f'Family{g}Part{k}.lean'] = family_cert(g, k)
    out[EV / 'Certificates' / 'FamilyRows.lean'] = family_rows()
    for s in range(7):
        parts = ROW_PARTS[NROWS[s]]
        for k in range(len(parts) - 1):
            name, text = rows_data(s, k)
            out[EV / 'Data' / f'{name}.lean'] = text
        out[EV / 'Certificates' / f'Rows{s}.lean'] = rows_cert(s)
    out[EV / 'Data' / 'Lists.lean'] = lists()
    if nodes:
        for k in range((NODES + NODES_PER_MODULE - 1) // NODES_PER_MODULE):
            out[EV / 'Certificates' / 'Nodes' / f'Nodes{k}.lean'] = node_module(k)
        for g in range(NSHARDS):
            out[EV / 'Certificates' / f'Shards{g}.lean'] = node_shard(g)
        out[EV / 'NodesStored.lean'] = nodes_stored()
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--write', action='store_true')
    ap.add_argument('--no-nodes', action='store_true')
    ap.add_argument('--match', default=None)
    a = ap.parse_args()
    fs = files(not a.no_nodes)
    if a.match is not None:
        fs = {p: t for p, t in fs.items() if a.match in str(p)}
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
