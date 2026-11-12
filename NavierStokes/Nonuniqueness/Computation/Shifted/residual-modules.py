#!/usr/bin/env python3
"""Lean modules of the residual kernel of a field family.

The adaptation of `../Determinant/residual-kernel-modules.py` to a `Shifted.TableFamily`: the
trigonometric table, the field and profile families and the profile data are those of the route
(`Shifted.residualKernelOf`). For the shifted families TAG (Lower or Upper) it writes, under
Eigenvalue/Shifted/<TAG>/,
  ResidualData/Pressure<k>.lean      the packed pressure rows `pressFast family m`, m < 300,
                                     computed during elaboration, 100 rows per module;
  ResidualData/PressureRows.lean     their lookup;
  ResidualData/PressureCheck<k>.lean the kernel compares the stored rows of one range with
                                     `pressFast family`;
  ResidualData/Lists.lean            the data lists of the seven sources (the energy data rows of
                                     the family for the sources 0 to 2 and the rows `qRow` of the
                                     table Q = P/4 - mu W(B) for 4 to 6, from the last row), their
                                     sums computed during elaboration and their lookups;
  ResidualData/ListsCheck.lean       the lengths, the sums and the field and pressure lists;
  ResidualData/TableGuard<c>.lean    the bound 2^44 of the rows of the component c;
  ResidualData.lean                  the data rows as a `Shifted.ResidualData family`;
  ResidualNodes/Nodes<k>.lean        the packed pairings of fifteen nodes, computed beforehand by
                                     the compiled `nodePack` and read by `precomputed%` (written
                                     through `mark` of scripts/precomputed.py, with the size and
                                     hash of their data files), and their kernel checks
                                     `nodeCheck`, one node after the other (about 105 s and
                                     5.3 GB per module);
  ResidualNodes/Shard<g>.lean        the checks of thirty nodes (two node modules) collected;
  ResidualNodes.lean                 the lookup of the pairings of every node and its check;
and, for every family (also Zero, the stored odd fields of the determinant route, whose data rows
`Zero/ResidualData.lean` and node pairings `Determinant.resNodeLitN` are those of the route),
  ResidualStages/Data<s>.lean, Check<s>Part<k>.lean, ResidualStages.lean
                                     the weighted columns of the seven sources and their checks;
  ResidualBudgets/Field<k>Data.lean, Field<k>Part<q>.lean, ResidualBudgets.lean
                                     the budgets of the field series and their checks;
  ResidualRowBudgets.lean            the bounds of the residual and pressure rows;
  ResidualPairings.lean              the pairings of every node;
  ResidualGrams/Block<k>.lean, Centers.lean, GramCheck.lean, DefectCheck.lean, ResidualGrams.lean
                                     the node sums, the Gram and defect centers and their checks.

  python3 residual-modules.py --tag Lower --write
Without --write the script compares the files on disk with the generated text.
"""
import argparse, importlib.util, sys, textwrap, re
from pathlib import Path
_spec = importlib.util.spec_from_file_location(
    'precomputed', Path(__file__).resolve().parents[4] / 'scripts' / 'precomputed.py')
precomputed = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(precomputed)

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent

HEADER = """/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module
"""
SCRIPT = '`Computation/Shifted/residual-modules.py`'
GEN = 'NavierStokes.Nonuniqueness.Eigenvalue.Shifted'
DATA_ROWS = [301, 302, 301, 300, 301, 301, 301]
PRESS_PARTS = [0, 100, 200, 300]
TABLE_PARTS = [0, 80, 160, 240, 301]
NODES, NODES_PER_MODULE, SHARD_MODULES = 1807, 15, 2
SHARD_NODES = NODES_PER_MODULE * SHARD_MODULES
NSHARDS = (NODES + SHARD_NODES - 1) // SHARD_NODES
NMODULES = (NODES + NODES_PER_MODULE - 1) // NODES_PER_MODULE
SHIFT = {'Lower': '21/200', 'Upper': '3/25'}


def names(tag):
    return f'NavierStokes.Nonuniqueness.Shifted.{tag}', f'{GEN}.{tag}'


def wrap(text, indent=''):
    """Fill a paragraph to lines of at most 100 characters, without breaking code spans."""
    keep = re.sub(r'`[^`]*`', lambda m: m.group(0).replace(' ', ' '), text)
    out = textwrap.fill(keep, 100, initial_indent=indent, subsequent_indent=indent,
                        break_long_words=False, break_on_hyphens=False)
    return out.replace(' ', ' ')


def wrap_items(items, indent):
    lines, cur = [], ''
    for i, it in enumerate(items):
        piece = it + (', ' if i + 1 < len(items) else '')
        if len(indent) + len(cur) + len(piece.rstrip()) > 100:
            lines.append(cur.rstrip())
            cur = ''
        cur += piece
    lines.append(cur.rstrip())
    return ('\n' + indent).join(lines)


def tree(name, var, n, indent='  '):
    """A balanced `if` tree over the constants `name_0 .. name_(n-1)`."""
    def go(lo, hi, ind):
        if hi - lo == 1:
            return f'{ind}{name}{lo}'
        mid = (lo + hi) // 2
        return (f'{ind}if {var} < {mid} then\n' + go(lo, mid, ind + '  ') + f'\n{ind}else\n' +
                go(mid, hi, ind + '  '))
    return go(0, n, indent)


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


def module(imports, title, doc, ns, body, opens='', async_off=True):
    opt = '\nset_option Elab.async false\n' if async_off else ''
    op = f'\n{opens}\n' if opens else ''
    return HEADER + f"""
{imports}

/-!
# {title}

{wrap(doc)}
-/

@[expose] public section
{opt}
namespace {ns}
{op}
{body}

end {ns}
"""


def pressure_rows(tag, k):
    ns, pkg = names(tag)
    lo, hi = PRESS_PARTS[k], PRESS_PARTS[k + 1]
    body = '\n\n'.join(f'/-- Pressure row `{m}`. -/\ndef pressureRow_{m} : ℕ :=\n'
                       f'  nat_literal% (pressFast family {m})' for m in range(lo, hi))
    imps = (f'public import {GEN}.ResidualPressureData\npublic import {pkg}.Family\n'
            f'public import CAS.Numerics.NatLiteral\n'
            f'meta import {GEN}.ResidualPressureData\nmeta import {pkg}.Family')
    return module(imps, f'Pressure rows of the {tag.lower()} family, rows {lo} to {hi - 1}',
                  f'The packed pressure rows `pressFast family m`, `{lo} ≤ m < {hi}`, of the '
                  f'shifted fields of the {tag.lower()} endpoint (slot `150 a + l` of 128 bits), '
                  f'computed during elaboration. Written by {SCRIPT}.', ns, body, async_off=False)


def pressure_lookup(tag):
    ns, pkg = names(tag)
    imps = '\n'.join(f'public import {pkg}.ResidualData.Pressure{k}' for k in range(3))
    body = f'/-- The pressure row `m`. -/\ndef pressureRowAt (m : ℕ) : ℕ :=\n' + \
        tree('pressureRow_', 'm', 300)
    return module(imps, f'Pressure rows of the {tag.lower()} family',
                  f'The lookup `pressureRowAt` of the 300 packed pressure rows '
                  f'`pressFast family m` (`ResidualData.Pressure*`) by a balanced tree of '
                  f'comparisons. `ResidualData.PressureCheck*` compare them with their definition. '
                  f'Written by {SCRIPT}.', ns, body, async_off=False)


def pressure_cert(tag, k):
    ns, pkg = names(tag)
    lo, hi = PRESS_PARTS[k], PRESS_PARTS[k + 1]
    imps = (f'public import {pkg}.ResidualData.PressureRows\n'
            f'public import CAS.Numerics.Tactic\n'
            f'meta import {pkg}.ResidualData.PressureRows')
    body = f"""/-- The pressure rows `{lo}` to `{hi - 1}` are the fast rows. -/
theorem pressureRow_check{k} (j : Fin {hi - lo}) :
    pressureRowAt ({lo} + j) = pressFast family ({lo} + j) := by
  revert j
  cega [fast, batch := 10]"""
    return module(imps, f'The pressure rows of the {tag.lower()} family, rows {lo} to {hi - 1}',
                  f'Every stored pressure row in this range is `pressFast family`. Written by '
                  f'{SCRIPT}.', ns, body, async_off=False)


def data_lists(tag):
    ns, pkg = names(tag)
    mods = ([f'{pkg}.EnergyData.Rows{s}' for s in range(3)] + [f'{pkg}.ResidualData.PressureRows'] +
            [f'{pkg}.QRows{c}Part{k}' for c in range(3) for k in range(len(TABLE_PARTS) - 1)])
    imps = '\n'.join([f'public import {m}' for m in mods] +
                     ['public import CAS.Numerics.NatLiteralPrivate',
                      'public import CAS.Numerics.PackedListComb'] +
                     [f'meta import {m}' for m in mods] +
                     ['meta import CAS.Numerics.PackedListComb'])
    what = ['the radial c-forms', 'the polar stencil c-forms', 'the swirl c-forms',
            'the pressure rows', 'the radial component of the table',
            'the polar component of the table', 'the swirl component of the table']
    row = ['energyData0_{}', 'energyData1_{}', 'energyData2_{}', 'pressureRow_{}',
           'qRow0_{}', 'qRow1_{}', 'qRow2_{}']
    parts = []
    for s in range(7):
        items = wrap_items([row[s].format(m) for m in reversed(range(DATA_ROWS[s]))], '    ')
        parts.append(f"""/-- The data rows of source `{s}` ({what[s]}) from the last. -/
def dataList{s} : List ℕ :=
  [{items}]

/-- The sum of the data rows of source `{s}`. -/
def dataSum{s} : ℕ :=
  nat_literal_priv% (listRowSum dataList{s})""")
    chain = lambda f: '\n'.join(f'  cond (Nat.beq src {s}) {f}{s} <|' for s in range(6)) + \
        f'\n  {f}6'
    parts.append(f'/-- The data rows of the sources. -/\ndef dataLists (src : ℕ) : List ℕ :=\n'
                 f'{chain("dataList")}')
    parts.append(f'/-- The sums of the data rows of the sources. -/\ndef dataSums (src : ℕ) : ℕ :=\n'
                 f'{chain("dataSum")}')
    return module(imps, f'The data lists of the residual kernel of the {tag.lower()} family',
                  f'The data rows of the seven sources of the residual kernel for the shifted '
                  f'fields of the {tag.lower()} endpoint, each list from the last row: the energy '
                  f'data rows of the family (sources `0` to `2`), its pressure rows (`3`) and the '
                  f'three components of the subtracted table `Q` (`4` to `6`, the rows `qRow` of '
                  f'`QRows`), with their sums '
                  f'computed during elaboration. Written by {SCRIPT}.', ns, '\n\n'.join(parts),
                  opens='open CAS.Numerics')


def lists_cert(tag):
    ns, pkg = names(tag)
    imps = (f'public import {pkg}.ResidualData.Lists\npublic import {pkg}.EnergyData\n'
            f'public import {pkg}.QRows\npublic import CAS.Numerics.PackedListComb')
    lens = ' ∧ '.join(f'dataList{s}.length = {DATA_ROWS[s]}' for s in range(7))
    body = [f"""/-- The lengths of the data lists. -/
theorem dataList_length :
{wrap(lens, '    ')} := by
  decide +kernel"""]
    for s in range(7):
        body.append(f"""/-- The stored sum of source `{s}` is the sum of its rows. -/
theorem dataSum{s}_check : dataSum{s} = listRowSum dataList{s} := by
  decide +kernel""")
    for s in range(3):
        body.append(f"""/-- The data list of source `{s}`, read from its first row, is the energy data table. -/
theorem dataList{s}_check :
    listCheckFrom (energyDataTable {s}) (fun _ ↦ true) 0 dataList{s}.reverse = true := by
  decide +kernel""")
    body.append(f"""/-- The data list of the pressure source, read from its first row, is the lookup of the
pressure rows. -/
theorem dataList3_check :
    listCheckFrom pressureRowAt (fun _ ↦ true) 0 dataList3.reverse = true := by
  decide +kernel""")
    for c in range(3):
        body.append(f"""/-- The data list of the component `{c}` of the table, read from its first row, is the
lookup `qRowAt {c}`. -/
theorem dataList{4 + c}_check :
    listCheckFrom (qRowAt {c}) (fun _ ↦ true) 0 dataList{4 + c}.reverse = true := by
  decide +kernel""")
    return module(imps, f'The data lists of the {tag.lower()} family',
                  f'The lengths and the stored sums of the data lists of the residual kernel, '
                  f'and the field, pressure and table lists, read from the first row, against the '
                  f'energy data table and the lookups of the pressure rows and of `Q` (one check each, '
                  f'`listCheckFrom`). Written by {SCRIPT}.', ns, '\n\n'.join(body),
                  opens='open CAS.Numerics')


def table_guard(tag, c):
    ns, pkg = names(tag)
    imps = (f'public import {pkg}.ResidualData.Lists\n'
            f'public import CAS.Numerics.PackedLinearAlgebra')
    body = f"""/-- Every row of the component `{c}` of the table has entries at most `2 ^ 44` in absolute
value. -/
theorem dataList{4 + c}_guard : dataList{4 + c}.all (signedGuardCheck 128 45 3750) = true := by
  decide +kernel"""
    return module(imps, f'The bound of the subtracted table of the {tag.lower()} family, '
                  f'component {c}',
                  f'Every row of the component `{c}` of the table subtracted by the residual '
                  f'kernel passes `signedGuardCheck 128 45 3750`: all 3750 entries are at most '
                  f'`2 ^ 44` in absolute value. Written by {SCRIPT}.', ns, body,
                  opens='open CAS.Numerics')


def data_instance(tag):
    ns, pkg = names(tag)
    imps = '\n'.join([f'public import {pkg}.ResidualData.ListsCheck'] +
                     [f'public import {pkg}.ResidualData.PressureCheck{k}' for k in range(3)] +
                     [f'public import {pkg}.ResidualData.TableGuard{c}' for c in range(3)] +
                     [f'public import {GEN}.ResidualInstance'])
    L = 'dataList_length'
    lens = [f'{L}.1', f'{L}.2.1', f'{L}.2.2.1', f'{L}.2.2.2.1', f'{L}.2.2.2.2.1',
            f'{L}.2.2.2.2.2.1', f'{L}.2.2.2.2.2.2']
    press = []
    for k in range(3):
        lo, hi = PRESS_PARTS[k], PRESS_PARTS[k + 1]
        press.append((lo, hi))
    body = f"""/-- The field sources: their data specification and their rows. -/
theorem dataSpec_field {{src : ℕ}} (hs : src < 3) :
    (residualKernelOf dataLists dataSums).DataSpec src ∧ ∀ {{m}}, m < srcRows 300 src →
      (residualKernelOf dataLists dataSums).dataRow src m = dataFast family src m := by
  interval_cases src
  · exact dataSpec_of_isDataTable isDataTable (by norm_num) {lens[0]} dataSum0_check
      dataList0_check
  · exact dataSpec_of_isDataTable isDataTable (by norm_num) {lens[1]} dataSum1_check
      dataList1_check
  · exact dataSpec_of_isDataTable isDataTable (by norm_num) {lens[2]} dataSum2_check
      dataList2_check

/-- The pressure rows of the list are the fast pressure rows. -/
theorem dataList3_getD {{m : ℕ}} (hm : m < 300) :
    dataList3.reverse.getD m 0 = pressFast family m := by
  have h := (listCheckFrom_spec dataList3_check (k := m)
    (by rw [List.length_reverse, {lens[3]}]; exact hm)).1
  rw [Nat.zero_add] at h
  rw [h]
  rcases lt_or_ge m 100 with h1 | h1
  · simpa using pressureRow_check0 ⟨m, h1⟩
  rcases lt_or_ge m 200 with h2 | h2
  · simpa [Nat.add_sub_cancel' h1] using pressureRow_check1 ⟨m - 100, by omega⟩
  · simpa [Nat.add_sub_cancel' h2] using pressureRow_check2 ⟨m - 200, by omega⟩

/-- The pressure source: its data specification and its rows. -/
theorem dataSpec_pressure :
    (residualKernelOf dataLists dataSums).DataSpec 3 ∧ ∀ {{m}}, m < 300 →
      (residualKernelOf dataLists dataSums).dataRow 3 m = pressFast family m :=
  dataSpec_of_pressure {lens[3]} dataSum3_check fun _ hm ↦ dataList3_getD hm

/-- **The data rows of the residual kernel of the family.** -/
def residualData : ResidualData family where
  data := dataLists
  dataSum := dataSums
  dataSpec {{src}} hs := by
    interval_cases src
    · exact (dataSpec_field (by norm_num)).1
    · exact (dataSpec_field (by norm_num)).1
    · exact (dataSpec_field (by norm_num)).1
    · exact dataSpec_pressure.1
    · exact dataSpec_of_guard {lens[4]} dataSum4_check dataList4_guard
    · exact dataSpec_of_guard {lens[5]} dataSum5_check dataList5_guard
    · exact dataSpec_of_guard {lens[6]} dataSum6_check dataList6_guard
  dataRow_field hs _ hm := (dataSpec_field hs).2 hm
  dataRow_pressure hm := dataSpec_pressure.2 hm"""
    return module(imps, f'The residual data of the {tag.lower()} family',
                  f'The data rows of the residual kernel for the shifted fields of the '
                  f'{tag.lower()} endpoint as a `Shifted.ResidualData family`: the field sources '
                  f'are the energy data rows of the family (`isDataTable`), the pressure rows are '
                  f'`pressFast family`, and the rows of the subtracted table pass the bound check. '
                  f'Written by {SCRIPT}.', ns, body,
                  opens='open CAS.Numerics\nopen Determinant (srcRows)', async_off=False)


def node_stmt(j, lit, indent):
    return (f'residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v {j})\n'
            f'{indent}  (fun v ↦ residualKernel.profStage1 v {j}) {j} {lit} = true')


def node_module(tag, k):
    ns, pkg = names(tag)
    lo, hi = NODES_PER_MODULE * k, min(NODES, NODES_PER_MODULE * (k + 1))
    parts = []
    for j in range(lo, hi):
        parts.append(f"""/-- The packed pairings at the node `{j}`. -/
def nodeLit{j} : ℕ :=
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v {j})
    (fun v ↦ residualKernel.profStage1 v {j}) {j})

/-- The check of the node `{j}`. -/
theorem nodeLit{j}_check :
    {node_stmt(j, f'nodeLit{j}', '    ')} := by
  decide +kernel""")
    imps = (f'public import {pkg}.ResidualData.Lists\npublic import {GEN}.ResidualKernel\n'
            f'public import CAS.Numerics.NatLiteral\n'
            f'meta import {pkg}.ResidualData.Lists\nmeta import {GEN}.ResidualKernel')
    text = module(imps, f'The residual pairings of the {tag.lower()} family at the nodes {lo} to '
                  f'{hi - 1}',
                  f'For every node `j` of this range, `nodeLit{lo}` to `nodeLit{hi - 1}` store the '
                  f'packed pairings of the 25 shifted fields of the {tag.lower()} endpoint at '
                  f'`β = jπ/3612` (computed beforehand by the compiled code of `nodePack` and '
                  f'read from their data files by `precomputed%`), and the kernel checks '
                  f'`nodeCheck` with them: the bounds of the '
                  f'node constants, the guards of the series and of the rounded residual rows, '
                  f'and the packed pairings equal to the stored value. Written by {SCRIPT}.',
                  ns, '\n\n'.join(parts), opens='open Determinant (residualKernel residualRows)')
    return keep_meta(precomputed.mark(text, f'{pkg}.ResidualNodes.Nodes{k}'), PRECOMPUTED_WHY)


def node_shard(tag, g):
    ns, pkg = names(tag)
    lo, hi = SHARD_NODES * g, min(NODES, SHARD_NODES * (g + 1))
    mods = range(SHARD_MODULES * g, (hi + NODES_PER_MODULE - 1) // NODES_PER_MODULE)
    imps = '\n'.join(f'public import {pkg}.ResidualNodes.Nodes{k}' for k in mods)
    t = tree('nodeLit', 'i', hi - lo)
    # shift the leaves to the global indices
    t = re.sub(r'nodeLit(\d+)', lambda m: f'nodeLit{lo + int(m.group(1))}', t)
    cases = '\n'.join(f'  · exact nodeLit{j}_check' for j in range(lo, hi))
    body = f"""/-- The stored packed pairings of the node `{lo} + i`. -/
def nodeLitG{g} (i : ℕ) : ℕ :=
{t}

/-- The checks of the nodes `{lo}` to `{hi - 1}`. -/
theorem shard{g}_check {{i : ℕ}} (hi : i < {hi - lo}) :
    {node_stmt(f'({lo} + i)', f'(nodeLitG{g} i)', '    ')} := by
  interval_cases i
{cases}"""
    return module(imps, f'The residual node checks of the {tag.lower()} family, nodes {lo} to '
                  f'{hi - 1}',
                  f'The stored packed pairings of the node `{lo} + i` (`nodeLitG{g} i`) and the '
                  f'checks of the nodes {lo} to {hi - 1} (`ResidualNodes.Nodes{mods[0]}` to '
                  f'`Nodes{mods[-1]}`) in one statement. Written by {SCRIPT}.', ns, body,
                  opens='open Determinant (residualKernel residualRows)', async_off=False)


def nodes_stored(tag):
    ns, pkg = names(tag)
    imps = '\n'.join(f'public import {pkg}.ResidualNodes.Shard{g}' for g in range(NSHARDS))
    arms = '\n'.join(f'  | {g} => nodeLitG{g} (j % {SHARD_NODES})' for g in range(NSHARDS - 1))
    arms += f'\n  | _ => nodeLitG{NSHARDS - 1} (j % {SHARD_NODES})'
    cases = []
    for g in range(NSHARDS):
        n = min(NODES, SHARD_NODES * (g + 1)) - SHARD_NODES * g
        cases.append(f'  · have := shard{g}_check (show j % {SHARD_NODES} < {n} by omega)\n'
                     f'    rwa [show {SHARD_NODES * g} + j % {SHARD_NODES} = j by omega] at this')
    cases = '\n'.join(cases)
    body = f"""/-- The stored packed pairings of the node `j`. -/
def nodeLitN (j : ℕ) : ℕ :=
  match j / {SHARD_NODES} with
{arms}

/-- The check of every node. -/
theorem nodeLitN_check {{j : ℕ}} (hj : j < {NODES}) :
    {node_stmt('j', '(nodeLitN j)', '    ')} := by
  unfold nodeLitN
  have hg : j / {SHARD_NODES} < {NSHARDS} := by omega
  interval_cases hq : j / {SHARD_NODES}
{cases}"""
    return module(imps, f'The residual node checks of the {tag.lower()} family',
                  f'The stored packed pairings of the node `j < {NODES}` (`nodeLitN j`), the check '
                  f'of every node (`nodeLitN_check`): the bounds of the node constants, the guards '
                  f'of the series and of the rounded residual rows, and the packed pairings equal '
                  f'to the stored value. Written by {SCRIPT}.', ns, body,
                  opens='open Determinant (residualKernel residualRows)',
                  async_off=False)



def stage_what(tag, s):
    """What the data source `s` holds: the subtracted table is `P` for Zero and `Q` otherwise."""
    t = 'P' if tag == 'Zero' else 'Q'
    return ['the radial c-forms', 'the stencil c-forms', 'the swirl c-forms', 'the pressure rows',
            f'the radial component of `{t}`', f'the polar component of `{t}`',
            f'the swirl component of `{t}`'][s]
STAGE_PARTS = [(lo, min(lo + 2, 25)) for lo in range(0, 25, 2)]
BUDGET_FIELDS = [(0, 13, [(0, 7), (7, 13)]), (13, 12, [(0, 6), (6, 12)])]
NB, BS = 37, 50


def by_parts(var, parts, name):
    """The case split of `var` over the ranges `parts`, closing each range with `name k`."""
    lines = []
    for k, (lo, hi) in enumerate(parts[:-1]):
        lines.append(f'  by_cases h{k} : {var}.val < {hi}\n  · exact {name}{k} {var} (by omega) h{k}')
    lines.append(f'  · exact {name}{len(parts) - 1} {var} (by omega) (by omega)')
    return '\n'.join(lines)


def stage_data(tag, s):
    ns, pkg = names(tag)
    imps = (f'public import {GEN}.ResidualMagnitudeSums\npublic import {pkg}.ResidualData\n'
            f'public import CAS.Numerics.NatLiteral\n'
            f'meta import {GEN}.ResidualMagnitudeSums\nmeta import {pkg}.ResidualData')
    body = (f'/-- The weighted absolute columns of the data source `{s}`. -/\n'
            f'def stageLit{s} : ℕ := nat_literal% (resStagePack residualData {s})')
    return module(imps, f'The weighted columns of the {tag.lower()} family, source {s}',
                  f'The weighted absolute columns `resStageField residualData {s} a` of the data rows '
                  f'of source `{s}` ({stage_what(tag, s)}) for the 25 fields, computed during '
                  f'elaboration. `ResidualStages.Check{s}Part*` check them field by field. Written by '
                  f'{SCRIPT}.', ns, body, async_off=False)


def stage_check(tag, s, k):
    ns, pkg = names(tag)
    lo, hi = STAGE_PARTS[k]
    imps = (f'public import {pkg}.ResidualStages.Data{s}\n'
            f'public import CAS.Numerics.Tactic\n'
            f'meta import {pkg}.ResidualStages.Data{s}')
    body = f"""/-- The weighted columns of source `{s}` at the fields `{lo}` to `{hi - 1}`. -/
theorem stageLit{s}_check{k} : ∀ a : Fin 25, {lo} ≤ a.val → a.val < {hi} →
    resStageCheck residualData stageLit{s} {s} a = true := by
  cega [fast, batch := 1]"""
    return module(imps, f'The weighted columns of the {tag.lower()} family, source {s}, fields {lo} '
                  f'to {hi - 1}',
                  f'The check of the stored weighted columns of source `{s}` against the data rows, '
                  f'field by field, with `cega [fast]`. Written by {SCRIPT}.', ns, body,
                  async_off=False)


def stages_instance(tag):
    ns, pkg = names(tag)
    imps = '\n'.join(f'public import {pkg}.ResidualStages.Check{s}Part{k}'
                     for s in range(7) for k in range(len(STAGE_PARTS)))
    chain = '\n'.join(f'  cond (Nat.beq src {s}) stageLit{s} <|' for s in range(6)) + '\n  stageLit6'
    thms = '\n\n'.join(f"""/-- The weighted columns of source `{s}` at every field. -/
theorem stageLit{s}_check (a : Fin 25) : resStageCheck residualData stageLit{s} {s} a = true := by
{by_parts('a', STAGE_PARTS, f'stageLit{s}_check')}""" for s in range(7))
    cases = '\n'.join(f'  · exact stageLit{s}_check ⟨a, ha⟩' for s in range(7))
    body = f"""/-- The stored weighted columns of the source `src`. -/
def stageLitAt (src : ℕ) : ℕ :=
{chain}

{thms}

/-- The stored weighted columns of every source at every field. -/
theorem stageLitAt_check {{src a : ℕ}} (hs : src < 7) (ha : a < 25) :
    resStageCheck residualData (stageLitAt src) src a = true := by
  interval_cases src
{cases}

/-- **The data rows of the family with their weighted columns.** -/
def residualStages : ResidualStages family :=
  {{ residualData with
    stageLit := stageLitAt
    stageLit_check := stageLitAt_check }}"""
    return module(imps + '\nimport Mathlib.Tactic.IntervalCases',
                  f'The weighted columns of the {tag.lower()} family',
                  f'The stored weighted absolute columns of the seven sources of the residual kernel '
                  f'of the {tag.lower()} family (`stageLitAt`), checked against the data rows '
                  f'(`stageLitAt_check`, from `ResidualStages.Check*`), and the data rows with these '
                  f'columns as a `Shifted.ResidualStages family`. Written by {SCRIPT}.', ns, body,
                  async_off=False)


def budget_data(tag, k):
    ns, pkg = names(tag)
    first, count, _ = BUDGET_FIELDS[k]
    imps = (f'public import {GEN}.ResidualRowBudget\npublic import {pkg}.ResidualStages\n'
            f'public import CAS.Numerics.NatLiteral\n'
            f'meta import {GEN}.ResidualRowBudget\nmeta import {pkg}.ResidualStages')
    body = (f'/-- The numerators `resSL1Nat residualStages ({first} + i) p`, slot `16 i + p` of `256` '
            f'bits. -/\n'
            f'def sl1Lit{k} : ℕ :=\n  nat_literal% (packSlots 256 {16 * count} fun t ↦\n'
            f'    resSL1Nat residualStages ({first} + t / 16) (t % 16))\n\n'
            f'/-- The numerators `resXANat residualStages ({first} + i) p`, slot `16 i + p` of `256` '
            f'bits. -/\n'
            f'def xaLit{k} : ℕ :=\n  nat_literal% (packSlots 256 {16 * count} fun t ↦\n'
            f'    resXANat residualStages ({first} + t / 16) (t % 16))')
    return module(imps, f'The budgets of the field series of the {tag.lower()} family, fields '
                  f'{first} to {first + count - 1}',
                  f'The numerators `resSL1Nat` and `resXANat` of the bounds of the `ℓ¹` errors and '
                  f'sizes of the field series `p < 16` of the fields `{first} ≤ a < {first + count}`, '
                  f'computed during elaboration. `ResidualBudgets.Field{k}Part*` check them. Written '
                  f'by {SCRIPT}.', ns, body, opens='open CAS.Numerics',
                  async_off=False)


def budget_pred(k):
    first = BUDGET_FIELDS[k][0]
    return (f'natAll 16 (fun p ↦\n      Nat.beq (slot 256 (16 * i + p) sl1Lit{k}) '
            f'(resSL1Nat residualStages ({first} + i) p) &&\n'
            f'        Nat.beq (slot 256 (16 * i + p) xaLit{k}) '
            f'(resXANat residualStages ({first} + i) p)) = true')


def budget_check(tag, k, q):
    ns, pkg = names(tag)
    first, count, parts = BUDGET_FIELDS[k]
    lo, hi = parts[q]
    imps = (f'public import {pkg}.ResidualBudgets.Field{k}Data\n'
            f'public import CAS.Numerics.Tactic\n'
            f'meta import {pkg}.ResidualBudgets.Field{k}Data')
    body = f"""/-- The budgets of the fields `{first + lo}` to `{first + hi - 1}`. -/
theorem fieldBudget{k}_check{q} : ∀ i : Fin {count}, {lo} ≤ i.val → i.val < {hi} →
    {budget_pred(k)} := by
  cega [fast, batch := 1]"""
    return module(imps, f'The budgets of the field series of the {tag.lower()} family, fields '
                  f'{first + lo} to {first + hi - 1}',
                  f'The check of the stored budget numerators of these fields with `cega [fast]`. '
                  f'Written by {SCRIPT}.', ns, body, opens='open CAS.Numerics',
                  async_off=False)


def budgets_instance(tag):
    ns, pkg = names(tag)
    imps = '\n'.join(f'public import {pkg}.ResidualBudgets.Field{k}Part{q}'
                     for k in range(2) for q in range(2))
    thms = '\n\n'.join(f"""/-- The budgets of the fields `{BUDGET_FIELDS[k][0]}` to `{BUDGET_FIELDS[k][0] + BUDGET_FIELDS[k][1] - 1}`. -/
theorem fieldBudget{k}_check : ∀ i : Fin {BUDGET_FIELDS[k][1]}, {budget_pred(k)} := by
  intro i
{by_parts('i', BUDGET_FIELDS[k][2], f'fieldBudget{k}_check')}""" for k in range(2))
    body = f"""{thms}

/-- **The weighted columns of the family with the budgets of its field series.** -/
def residualBudgets : ResidualBudgets family :=
  {{ residualStages with
    sl1Lit0 := sl1Lit0
    sl1Lit1 := sl1Lit1
    xaLit0 := xaLit0
    xaLit1 := xaLit1
    fieldBudget_check0 := fieldBudget0_check
    fieldBudget_check1 := fieldBudget1_check }}"""
    return module(imps + f'\npublic import {GEN}.ResidualRowBudgetStored',
                  f'The budgets of the field series of the {tag.lower()} family',
                  f'The stored numerators of the budgets of the field series of the {tag.lower()} '
                  f'family, checked (`ResidualBudgets.Field*`), as a `Shifted.ResidualBudgets '
                  f'family`. Written by {SCRIPT}.', ns, body, opens='open CAS.Numerics',
                  async_off=False)


def rowbudgets(tag):
    ns, pkg = names(tag)
    imps = (f'public import {pkg}.ResidualBudgets\npublic import {GEN}.ResidualRowBudgetNumbers\n'
            f'public import CAS.Numerics.NatLiteral\n'
            f'public import CAS.Numerics.Tactic\n'
            f'meta import {pkg}.ResidualBudgets\nmeta import {GEN}.ResidualRowBudgetNumbers')
    body = """/-- The row bounds over `2^80`, rounded up, slot `3 a + k` of `128` bits. -/
def errRowLit : ℕ := nat_literal% (packSlots 128 75 fun t ↦
  (resErrRowNat residualBudgets (t / 3) (t % 3) + 2 ^ 472 - 1) / 2 ^ 472)

/-- The pressure row bounds over `2^80`, rounded up, slot `2 a + k` of `128` bits. -/
def errYLit : ℕ := nat_literal% (packSlots 128 50 fun t ↦
  (resErrYNat residualBudgets (t / 2) (t % 2) + 2 ^ 152 - 1) / 2 ^ 152)

/-- The row bounds bound their numerators. -/
theorem errRowLit_check : ∀ t : Fin 75,
    Nat.ble (resErrRowNat residualBudgets (t / 3) (t % 3)) (slot 128 t errRowLit * 2 ^ 472) =
      true := by
  cega [fast, batch := 75]

/-- The pressure row bounds bound their numerators. -/
theorem errYLit_check : ∀ t : Fin 50,
    Nat.ble (resErrYNat residualBudgets (t / 2) (t % 2)) (slot 128 t errYLit * 2 ^ 152) =
      true := by
  cega [fast, batch := 50]

/-- **The budgets of the family with the bounds of its residual and pressure rows.** -/
def residualRowBudgets : ResidualRowBudgets family :=
  { residualBudgets with
    errRowLit := errRowLit
    errYLit := errYLit
    errRowLit_check := errRowLit_check
    errYLit_check := errYLit_check }"""
    return module(imps, f'The row bounds of the {tag.lower()} family',
                  f'The bounds of the residual rows and of the reduced pressure rows of the '
                  f'{tag.lower()} family over `2^80`, rounded up and checked against their numerators, '
                  f'as a `Shifted.ResidualRowBudgets family`. Written by {SCRIPT}.', ns,
                  'set_option exponentiation.threshold 2000\n\n' + body,
                  opens='open CAS.Numerics', async_off=False)


def pairings(tag):
    ns, pkg = names(tag)
    if tag == 'Zero':
        imps = (f'public import {pkg}.ResidualRowBudgets\npublic import {GEN}.ResidualGramNodes\n'
                f'public import NavierStokes.Nonuniqueness.Determinant.ResidualShardsStored')
        lit, chk = 'Determinant.resNodeLitN', 'Determinant.resNode_check'
        what = ('the stored pairings of every node of the route and their kernel checks '
                '(`Determinant.resNodeLitN`, `Determinant.resNode_check`)')
    else:
        imps = (f'public import {pkg}.ResidualNodes\npublic import {pkg}.ResidualRowBudgets\n'
                f'public import {GEN}.ResidualGramNodes')
        lit, chk = 'nodeLitN', 'nodeLitN_check'
        what = 'the stored pairings of every node and their kernel checks (`ResidualNodes`)'
    body = f"""/-- **The row budgets of the family with the pairings of every node.** -/
def residualNodes : ResidualNodes family :=
  {{ residualRowBudgets with
    nodeLit := {lit}
    nodeLit_check := {chk} }}"""
    return module(imps, f'The checked pairings of the {tag.lower()} family',
                  f'The row budgets of the {tag.lower()} family with {what}, as a '
                  f'`Shifted.ResidualNodes family`. Written by {SCRIPT}.', ns, body, async_off=False)


def block_len(k):
    return BS if k < NB - 1 else NODES - BS * (NB - 1)


def gram_block(tag, k):
    ns, pkg = names(tag)
    lo, n = BS * k, block_len(k)
    imps = (f'public import {GEN}.ResidualGramBlocks\npublic import {pkg}.ResidualPairings\n'
            f'public import CAS.Numerics.NatLiteral\n'
            f'meta import {GEN}.ResidualGramBlocks\nmeta import {pkg}.ResidualPairings')
    body = f"""/-- The node sums of the nodes `{lo}` to `{lo + n - 1}`. -/
def gramBlockLit{k} : ℕ := nat_literal% (gramBlockPack residualNodes {lo} {n})

/-- The block literal stores the node sums of its nodes. -/
theorem gramBlock{k}_spec : GramBlockSpec residualNodes gramBlockLit{k} {lo} {n} :=
  gramBlockSpec_of_check residualNodes (by decide +kernel)"""
    return module(imps, f'The residual node sums of the {tag.lower()} family, nodes {lo} to '
                  f'{lo + n - 1}',
                  f'The node sums of the nodes `{lo}` to `{lo + n - 1}` (`gramBlockLit{k}`), computed '
                  f'during elaboration by `gramBlockPack`; the kernel compares every slot with its node '
                  f'sum (`gramBlock{k}_spec`). Written by {SCRIPT}.', ns, body, async_off=False)


def gram_centers(tag):
    ns, pkg = names(tag)
    imps = '\n'.join([f'public import {pkg}.ResidualGrams.Block{k}' for k in range(NB)] +
                     [f'public import {GEN}.ResidualGramEnclosure',
                      'public import CAS.Numerics.NatLiteral',
                      'import Mathlib.Tactic.IntervalCases'] +
                     [f'meta import {pkg}.ResidualGrams.Block{k}' for k in range(NB)])
    arms = '\n'.join(f'  | {k} => gramBlockLit{k}' for k in range(NB - 1)) + \
        f'\n  | _ => gramBlockLit{NB - 1}'
    cases = '\n'.join(f'  · exact gramBlock{k}_spec' for k in range(NB))
    body = f"""/-- The block literal of the block `k`. -/
def gramBlockLitN (k : ℕ) : ℕ :=
  match k with
{arms}

/-- The block literals store the node sums of their blocks. -/
theorem gramBlocksSpec : GramBlocksSpec residualNodes gramBlockLitN := by
  intro k hk
  interval_cases k
{cases}

/-- The Gram centers of the pairs `a ≤ b < 25`, in signed slots of `128` bits. -/
def gramCenterLit : ℕ := nat_literal% (gramCenterPack gramBlockLitN)

/-- The defect centers and the absolute defect bounds of the fields, in signed slots of `128`
bits. -/
def defCenterLit : ℕ := nat_literal% (defCenterPack gramBlockLitN)"""
    return module(imps, f'The stored node sums and centers of the {tag.lower()} family',
                  f'The block literals of the {NB} blocks of `{BS}` nodes (`gramBlockLitN`, '
                  f'`gramBlocksSpec`) and the centers of the Gram sums and of the defect sums with the '
                  f'absolute defect bounds, computed during elaboration from the block totals '
                  f'(`gramCenterLit`, `defCenterLit`). Written by {SCRIPT}.', ns, body,
                  opens='open Determinant (gramCenterPack defCenterPack)', async_off=False)


def gram_checks(tag, which):
    ns, pkg = names(tag)
    imps = (f'public import {pkg}.ResidualGrams.Centers\n'
            f'public import CAS.Numerics.Tactic\n'
            f'meta import {pkg}.ResidualGrams.Centers')
    if which == 'Gram':
        body = """/-- The Gram enclosures pass their rational checks. -/
theorem gramEntries_check : ∀ p : Fin 625, (p : ℕ) % 25 ≤ p / 25 →
    gramEntryOk (gramTotal gramBlockLitN fun l ↦ gramBlockV l (p % 25) (p / 25))
      (gramTotal gramBlockLitN fun l ↦ gramBlockP l (p % 25) (p / 25))
      (gramTotal gramBlockLitN fun l ↦ gramBlockX l (p % 25) (p / 25))
      (gramTotal gramBlockLitN fun l ↦ gramBlockEP l (p % 25) (p / 25))
      (gramTotal gramBlockLitN fun l ↦ gramBlockEX l (p % 25) (p / 25))
      (signedSlot 128 (pairSlot (p % 25) (p / 25)) gramCenterLit) gramRad = true := by
  cega [batch := 25]"""
        title, doc = 'The Gram enclosures', 'Every Gram center encloses its kernel sum'
    else:
        body = """/-- The defect enclosures and the absolute defect bounds pass their rational checks. -/
theorem defEntries_check : ∀ a : Fin 25,
    defEntryOk (gramTotal gramBlockLitN fun l ↦ gramBlockP l a a)
      (gramTotal gramBlockLitN fun l ↦ gramBlockQ l a)
      (gramTotal gramBlockLitN fun l ↦ gramBlockEP l a a)
      (gramTotal gramBlockLitN fun l ↦ gramBlockEQ l a) (signedSlot 128 a defCenterLit) defRad =
        true ∧
    defAbsOk (gramTotal gramBlockLitN fun l ↦ gramBlockRP l a)
      (signedSlot 128 (25 + a) defCenterLit) = true := by
  cega [batch := 5]"""
        title, doc = 'The defect enclosures', 'Every defect center and absolute defect bound encloses its kernel sum'
    return module(imps, f'{title} of the {tag.lower()} family',
                  f'{doc} to `2^-49`, as a rational inequality with `π ∈ [piLower, piUpper]`, '
                  f'checked with `cega`. Written by {SCRIPT}.', ns, body,
                  opens='open CAS.Numerics\nopen Determinant (gramEntryOk defEntryOk defAbsOk '
                  'gramTotal gramBlockV gramBlockP\n  gramBlockX gramBlockEP gramBlockEX gramBlockQ '
                  'gramBlockEQ gramBlockRP pairSlot gramRad defRad)', async_off=False)


def grams_instance(tag):
    ns, pkg = names(tag)
    imps = (f'public import {pkg}.ResidualGrams.GramCheck\n'
            f'public import {pkg}.ResidualGrams.DefectCheck')
    body = """/-- **The checked pairings of the family with its node sums and enclosures.** -/
def residualGrams : ResidualGrams family :=
  { residualNodes with
    gramLit := gramBlockLitN
    gramLit_spec := gramBlocksSpec
    gramCenterLit := gramCenterLit
    defCenterLit := defCenterLit
    gramEntries_check := gramEntries_check
    defEntries_check := defEntries_check }"""
    return module(imps, f'The Gram enclosures of the {tag.lower()} family',
                  f'The node sums, the Gram and defect centers and their checks of the {tag.lower()} '
                  f'family as a `Shifted.ResidualGrams family`. Written by {SCRIPT}.', ns, body,
                  async_off=False)

def outputs(tag):
    base = ROOT / 'Eigenvalue' / 'Shifted' / tag
    out = {}
    for k in range(3 if tag != 'Zero' else 0):
        out[base / 'ResidualData' / f'Pressure{k}.lean'] = pressure_rows(tag, k)
        out[base / 'ResidualData' / f'PressureCheck{k}.lean'] = pressure_cert(tag, k)
    if tag != 'Zero':
        out[base / 'ResidualData' / 'PressureRows.lean'] = pressure_lookup(tag)
        for c in range(3):
            out[base / 'ResidualData' / f'TableGuard{c}.lean'] = table_guard(tag, c)
        out[base / 'ResidualData' / 'Lists.lean'] = data_lists(tag)
        out[base / 'ResidualData' / 'ListsCheck.lean'] = lists_cert(tag)
        out[base / 'ResidualData.lean'] = data_instance(tag)
        for k in range(NMODULES):
            out[base / 'ResidualNodes' / f'Nodes{k}.lean'] = node_module(tag, k)
        for g in range(NSHARDS):
            out[base / 'ResidualNodes' / f'Shard{g}.lean'] = node_shard(tag, g)
        out[base / 'ResidualNodes.lean'] = nodes_stored(tag)
    for src in range(7):
        out[base / 'ResidualStages' / f'Data{src}.lean'] = stage_data(tag, src)
        for k in range(len(STAGE_PARTS)):
            out[base / 'ResidualStages' / f'Check{src}Part{k}.lean'] = stage_check(tag, src, k)
    out[base / 'ResidualStages.lean'] = stages_instance(tag)
    for k in range(2):
        out[base / 'ResidualBudgets' / f'Field{k}Data.lean'] = budget_data(tag, k)
        for q in range(2):
            out[base / 'ResidualBudgets' / f'Field{k}Part{q}.lean'] = budget_check(tag, k, q)
    out[base / 'ResidualBudgets.lean'] = budgets_instance(tag)
    out[base / 'ResidualRowBudgets.lean'] = rowbudgets(tag)
    out[base / 'ResidualPairings.lean'] = pairings(tag)
    for k in range(NB):
        out[base / 'ResidualGrams' / f'Block{k}.lean'] = gram_block(tag, k)
    out[base / 'ResidualGrams' / 'Centers.lean'] = gram_centers(tag)
    out[base / 'ResidualGrams' / 'GramCheck.lean'] = gram_checks(tag, 'Gram')
    out[base / 'ResidualGrams' / 'DefectCheck.lean'] = gram_checks(tag, 'Defect')
    out[base / 'ResidualGrams.lean'] = grams_instance(tag)
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--tag', required=True, choices=['Lower', 'Upper', 'Zero'])
    ap.add_argument('--write', action='store_true')
    ap.add_argument('--match', default=None, help='only files whose path contains this')
    args = ap.parse_args()
    bad = 0
    outs = outputs(args.tag)
    if args.match:
        outs = {p: t for p, t in outs.items() if args.match in str(p)}
    for path, text in outs.items():
        if args.write:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text)
        elif not path.exists() or path.read_text() != text:
            print('differs:', path.relative_to(ROOT))
            bad += 1
    if not args.write:
        print('all modules match' if not bad else f'{bad} modules differ')
    sys.exit(1 if bad else 0)


if __name__ == '__main__':
    main()
