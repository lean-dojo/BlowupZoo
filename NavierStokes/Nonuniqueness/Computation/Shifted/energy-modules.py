#!/usr/bin/env python3
"""Lean modules of the energy kernel of a shifted field family.

The adaptation of `../Determinant/energy-kernel-modules.py` to a `Shifted.TableFamily`: the
angular rows, the moments and the trigonometric table are those of the route, which do not
depend on the fields (`Shifted.energyKernel`); for the family TAG (Lower or Upper) it writes,
under Eigenvalue/Shifted/<TAG>/,
  EnergyData/Rows<src>Part<k>.lean   the packed data rows `dataFast family src m` of source
                                     src < 3 (301, 302, 301 rows), computed during elaboration,
                                     about 100 rows per module, and
  EnergyData/Rows<src>.lean          their lookup;
  EnergyData/Check<src>Part<k>.lean  the kernel compares the stored rows of one range with
                                     `dataFast family` and checks the bound 2^44 by `dataGuard`;
  EnergyData.lean                    the data table and `isDataTable`.
With --nodes DIR (the node files of `../Determinant/energy-kernel-mirror.py --fields` on the fields
of the family) it also writes
  Computation/Shifted/Data/<TAG>/energy-shards-NN.json, EnergyNodes/Node<j>.lean and
  EnergyShards/Part<g>.lean          the stored sums of every node (44 bits at 2^k), one kernel
                                     check per node and module, and the checks of ten nodes
                                     collected;
  EnergyShards.lean                  the lookups of the stored sums, scales and bounds;
  Computation/Shifted/Data/<TAG>/energy-center.json and EnergyFrozen.lean
                                     the centers of the energy Gram matrix of the frozen fields
                                     with the weights 4 kappa_j and its enclosure.
The budgets are those of the route (square sums at most 2^344, rounding tolerance 2^374, scale
sum 2^372, node error 0.0204 by `Determinant.storedNodeErr_le`); with the weights 4 kappa_j,
kappa_j <= 2^40 / ampSLo_j, the enclosure radius is 1e-6 + 5.7828^2 22^3 0.0204 <= 7264.

  python3 energy-modules.py --tag Lower --write --nodes NODES
Without --write the script compares the files on disk with the generated text.
"""
import argparse, importlib.util, json, sys
from fractions import Fraction as Fr
from math import isqrt
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
spec = importlib.util.spec_from_file_location('ek', HERE.parent / 'Determinant' /
                                              'energy-kernel-modules.py')
ek = importlib.util.module_from_spec(spec)
spec.loader.exec_module(ek)

HEADER = """/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module
"""
SCRIPT = '`Computation/Shifted/energy-modules.py`'
DATA_ROWS, DATA_PARTS = ek.DATA_ROWS, ek.DATA_PARTS
NODES, GROUPS, SHARD_GROUP = ek.NODES, ek.GROUPS, ek.SHARD_GROUP
SHARD_R_BITS, STORED_BITS = ek.SHARD_R_BITS, ek.STORED_BITS
R_BITS, TOL_BITS, SCALE_BITS = 344, 374, 372
CENTER_BITS, WEIGHT_BITS = 30, 42
EPS = Fr(1, 10 ** 6)
SIGMA_MAX = Fr(57828, 10000)
NODE_ERR = Fr(204, 10000)
RADIUS = 7264


def names(tag):
    return (f'NavierStokes.Nonuniqueness.Shifted.{tag}',
            f'NavierStokes.Nonuniqueness.Eigenvalue.Shifted.{tag}')


def wrap(text):
    """Fill a paragraph to lines of at most 100 characters, without breaking code spans."""
    import re, textwrap
    keep = re.sub(r'`[^`]*`', lambda m: m.group(0).replace(' ', '\u00a0'), text)
    out = textwrap.fill(keep, 100, break_long_words=False, break_on_hyphens=False)
    return out.replace('\u00a0', ' ')


def data_rows(tag, src, k):
    ns, pkg = names(tag)
    lo, hi = DATA_PARTS[src][k], DATA_PARTS[src][k + 1]
    defs = '\n\n'.join(f'/-- Data row `{m}` of source `{src}`. -/\ndef energyData{src}_{m} : ℕ :=\n'
                       f'  nat_literal% (dataFast family {src} {m})' for m in range(lo, hi))
    doc = wrap(f'The packed rows `dataFast family {src} m`, `{lo} ≤ m < {hi}`, of the source '
               f'`{src}` of the shifted fields of the {tag.lower()} endpoint (slot `150 a + l` of '
               f'128 bits), computed during elaboration. Written by {SCRIPT}.')
    return HEADER + f"""
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.EnergyData
public import {pkg}.Family
public import CAS.Numerics.NatLiteral
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.EnergyData
meta import {pkg}.Family

/-!
# Data rows of the {tag.lower()} family, source {src}, rows {lo} to {hi - 1}

{doc}
-/

@[expose] public section

namespace {ns}

{defs}

end {ns}
"""


def data_lookup(tag, src):
    ns, pkg = names(tag)
    n = DATA_ROWS[src]
    imports = '\n'.join(f'public import {pkg}.EnergyData.Rows{src}Part{k}'
                        for k in range(len(DATA_PARTS[src]) - 1))
    doc = wrap(f'The lookup `energyData{src}At` of the {n} packed rows `dataFast family {src} m`, '
               f'`m < {n}`, of the source `{src}` (`EnergyData.Rows{src}Part*`) by a balanced tree '
               f'of comparisons. `EnergyData.Check{src}Part*` compare them with their definition. '
               f'Written by {SCRIPT}.')
    return HEADER + f"""
{imports}

/-!
# Data rows of the {tag.lower()} family, source {src}

{doc}
-/

@[expose] public section

namespace {ns}

/-- The data row `m` of source `{src}`. -/
def energyData{src}At (m : ℕ) : ℕ :=
{ek.lookup_tree(f'energyData{src}', 'm', n)}

end {ns}
"""


def data_cert(tag, src, k):
    ns, pkg = names(tag)
    lo, hi = DATA_PARTS[src][k], DATA_PARTS[src][k + 1]
    doc = wrap(f'Every stored data row of source `{src}` in this range is `dataFast family` and '
               f'passes the bound check `dataGuard` (every entry at most `2 ^ 44` in absolute '
               f'value). Written by {SCRIPT}.')
    return HEADER + f"""
public import {pkg}.EnergyData.Rows{src}
public import CAS.Numerics.Tactic
meta import {pkg}.EnergyData.Rows{src}

/-!
# The data rows of the {tag.lower()} family, source {src}, rows {lo} to {hi - 1}

{doc}
-/

@[expose] public section

namespace {ns}

open Determinant (dataGuard)

/-- The data rows `{lo}` to `{hi - 1}` of source `{src}` are the fast rows and pass the bound
check. -/
theorem energyData{src}_check{k} (j : Fin {hi - lo}) :
    energyData{src}At ({lo} + j) = dataFast family {src} ({lo} + j) ∧
      dataGuard (energyData{src}At ({lo} + j)) = true := by
  revert j
  cega [fast, batch := 10]

end {ns}
"""


def data_table(tag):
    ns, pkg = names(tag)
    imports = '\n'.join(f'public import {pkg}.EnergyData.Check{src}Part{k}'
                        for src in range(3) for k in range(len(DATA_PARTS[src]) - 1))

    def source(src):
        cuts = DATA_PARTS[src]
        lines = [f'    (fun m hm ↦ by']
        for k in range(len(cuts) - 2):
            lines += [f'      rcases lt_or_ge m {cuts[k + 1]} with h | h',
                      f'      · exact dataRow_of_part energyData{src}_check{k} (by omega) '
                      f'(by omega)']
        lines += [f'      exact dataRow_of_part energyData{src}_check{len(cuts) - 2} (by omega) '
                  f'(by omega))']
        return '\n'.join(lines)
    doc = wrap(f'`energyDataTable` is the data rows of the energy kernel for the shifted fields of '
               f'the {tag.lower()} endpoint: the stored rows of the three sources '
               f'(`EnergyData.Rows*`), checked against `dataFast family` with the bound check '
               f'(`EnergyData.Check*`), and the zero row outside; `isDataTable` is the hypothesis '
               f'of `Shifted.energyKernel_sound`. Written by {SCRIPT}.')
    return HEADER + f"""
{imports}
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.EnergyKernel

/-!
# The energy data rows of the {tag.lower()} family

{doc}
-/

@[expose] public section

namespace {ns}

/-- The data rows of the energy kernel of the family. -/
def energyDataTable : ℕ → ℕ → ℕ := dataTable energyData0At energyData1At energyData2At

/-- The data rows hold the data of the family. -/
theorem isDataTable : IsDataTable family energyDataTable :=
  isDataTable_dataTable
{source(0)}
{source(1)}
{source(2)}

end {ns}
"""


def node_cert(tag, g, j, k, rbits):
    ns, pkg = names(tag)
    lo, hi = ek.group_range(g)
    special = any(rbits[i] != SHARD_R_BITS for i in range(lo, hi))
    rad = f'(2 ^ {rbits[j]})' if special else 'energyShardR'
    path = f'../../../../Computation/Shifted/Data/{tag}/energy-shards-{g:02d}.json'
    n = 4 * 25 * 26 // 2
    checks = '\n\n'.join(f"""/-- The stored sums of program group `{c}` at node `{j}`. -/
theorem energyShard{j}_check{c} :
    (energyKernel energyDataTable).groupCheck (energyGroup {c}) {j} {rad} {k}
      (energyStoredGroup energyShardLit{j} {c}) = true := by
  decide +kernel""" for c in range(4))
    doc = wrap(f'At the node `{j}` the weighted Gram values of every pair of shifted fields of the '
               f'{tag.lower()} endpoint in each of the four program groups (`energyGroup`) are '
               f'within `2^{k}` of `2^{k}` times the stored values, and every row has square sum '
               f'at most `2^{rbits[j]}`. The stored values are the signed slots of '
               f'{STORED_BITS + 4} bits of one literal '
               f'(`Computation/Shifted/Data/{tag}/energy-shards-{g:02d}.json`, the four groups of '
               f'the pairs `a ≤ b` in turn). One kernel check per group, in sequence, so that the '
               f'kernel holds the rows of one group at a time. Written by {SCRIPT}.')
    return HEADER + f"""
public import {pkg}.EnergyData
public import CAS.Numerics.PackedJsonLiteral

/-!
# Energy shard of the {tag.lower()} family: node {j}

{doc}
-/

@[expose] public section

set_option Elab.async false

namespace {ns}

open CAS.Numerics Determinant

/-- The stored sums of node `{j}`. -/
def energyShardLit{j} : ℕ :=
  packed_int_literal% {STORED_BITS + 4} {n}
    (include_str "{path}") "n{j:03d}"

{checks}

end {ns}
"""


def shard_cert(tag, g, ks, rbits):
    ns, pkg = names(tag)
    lo, hi = ek.group_range(g)
    special = any(rbits[j] != SHARD_R_BITS for j in range(lo, hi))
    imports = '\n'.join(f'public import {pkg}.EnergyNodes.Node{j}' for j in range(lo, hi))
    lits = [f'energyShardLit{j}' for j in range(lo, hi)]
    scales = [str(k) for k in ks]
    cases = '\n'.join(f'  · intro c hc\n    interval_cases c\n' +
                      '\n'.join(f'    · exact energyShard{j}_check{c}' for c in range(4))
                      for j in range(lo, hi))
    radR, raddef = 'energyShardR', ''
    if special:
        radR = f'(energyShardRadG{g} i)'
        raddef = f"""/-- The bound of the square sums at node `{lo} + i`. -/
def energyShardRadG{g} (i : ℕ) : ℕ :=
{ek.if_tree('i', [f'2 ^ {rbits[j]}' for j in range(lo, hi)], '  ')}

"""
    sq = (f'`2^{SHARD_R_BITS}`' if not special else
          f'`2^{SHARD_R_BITS}` to `2^{max(rbits[lo:hi])}`')
    doc = wrap(f'The checks of the nodes {lo} to {hi - 1} (`EnergyNodes.Node{lo}` to '
               f'`Node{hi - 1}`, four kernel checks each) in one statement: at each node the '
               f'weighted Gram values of every pair of shifted fields of the {tag.lower()} '
               f'endpoint in each program group are within `2^k` of `2^k` times the stored '
               f'values and every row has square sum at most {sq}. Written by {SCRIPT}.')
    return HEADER + f"""
{imports}

/-!
# Energy shards of the {tag.lower()} family: nodes {lo} to {hi - 1}

{doc}
-/

@[expose] public section

namespace {ns}

open CAS.Numerics Determinant

/-- The stored sums of node `{lo} + i`. -/
def energyShardLitG{g} (i : ℕ) : ℕ :=
{ek.if_tree('i', lits, '  ')}

/-- The scale of the stored sums of node `{lo} + i`. -/
def energyShardScaleG{g} (i : ℕ) : ℕ :=
{ek.if_tree('i', scales, '  ')}

{raddef}/-- The checks of the nodes `{lo}` to `{hi - 1}`. -/
theorem energyShards{g}_check {{i : ℕ}} (hi : i < {hi - lo}) :
    ∀ c < 4, (energyKernel energyDataTable).groupCheck (energyGroup c) ({lo} + i)
      {radR} (energyShardScaleG{g} i)
      (energyStoredGroup (energyShardLitG{g} i) c) = true := by
  interval_cases i
{cases}

end {ns}
"""


def shards_stored(tag, rbits):
    ns, pkg = names(tag)
    imports = '\n'.join(f'public import {pkg}.EnergyShards.Part{g}' for g in range(GROUPS))
    special = [any(rbits[j] != SHARD_R_BITS for j in range(*ek.group_range(g)))
               for g in range(GROUPS)]
    last = GROUPS - 1

    def arms(fn):
        return ('\n'.join(f'  | {g} => {fn(g)}' for g in range(GROUPS - 1)) +
                f'\n  | _ => {fn(last)}')
    lits = arms(lambda g: f'energyShardLitG{g} (j % {SHARD_GROUP})')
    scales = arms(lambda g: f'energyShardScaleG{g} (j % {SHARD_GROUP})')
    rads = arms(lambda g: f'energyShardRadG{g} (j % {SHARD_GROUP})' if special[g]
                else 'energyShardR')
    cases = '\n'.join(f'  · have := energyShards{g}_check (show j % {SHARD_GROUP} < '
                      f'{ek.group_range(g)[1] - ek.group_range(g)[0]} by omega)\n'
                      f'    rwa [show {ek.group_range(g)[0]} + j % {SHARD_GROUP} = j by omega] '
                      f'at this'
                      for g in range(GROUPS))
    rmax = max(rbits)
    assert rmax <= R_BITS
    doc = wrap(f'The stored sums of the node `j ≤ {NODES - 1}` of the shifted fields of the '
               f'{tag.lower()} endpoint (`energyShardLitN j`, at the scale '
               f'`2^(energyShardScaleN j)`), the bound `energyShardRadN j ≤ 2^{R_BITS}` of the '
               f'square sums of its rows, and the check of every node (`energyShard_check`). '
               f'Written by {SCRIPT}.')
    return HEADER + f"""
{imports}

/-!
# The energy shards of the {tag.lower()} family

{doc}
-/

@[expose] public section

namespace {ns}

open CAS.Numerics Determinant

/-- The stored sums of node `j`. -/
def energyShardLitN (j : ℕ) : ℕ :=
  match j / {SHARD_GROUP} with
{lits}

/-- The scale of the stored sums of node `j`. -/
def energyShardScaleN (j : ℕ) : ℕ :=
  match j / {SHARD_GROUP} with
{scales}

/-- The bound of the square sums of the rows at node `j`. -/
def energyShardRadN (j : ℕ) : ℕ :=
  match j / {SHARD_GROUP} with
{rads}

/-- The square sums of the rows are at most `2^{R_BITS}`. -/
theorem energyShardRadN_le : ∀ j < {NODES}, energyShardRadN j ≤ 2 ^ {R_BITS} := by
  decide +kernel

/-- **The checks of every node.** -/
theorem energyShard_check {{j : ℕ}} (hj : j < {NODES}) :
    ∀ c < 4, (energyKernel energyDataTable).groupCheck (energyGroup c) j (energyShardRadN j)
      (energyShardScaleN j) (energyStoredGroup (energyShardLitN j) c) = true := by
  unfold energyShardLitN energyShardScaleN energyShardRadN
  have hg : j / {SHARD_GROUP} < {GROUPS} := by omega
  interval_cases hq : j / {SHARD_GROUP}
{cases}

end {ns}
"""


def amp_inputs():
    """The numerators at 2^-40 of the square-root bounds of the capture eigenvalues, `ampSLo` and
    `ampSHi` of `Eigenvalue.AmplificationData`: weightLo = sLo / 2^42, weightHi = sHi / 2^42."""
    d = json.loads((ROOT / 'Computation/Determinant/Data/amplification-certificate.json')
                   .read_text())
    return d['sLo'], d['sHi']


def energy_frozen(sums):
    """The centers at 2^-30 of the energy Gram matrix of the frozen fields with the weights
    4 kappa_j (pairs a <= b), midway between the values at the two ends of the weight bounds and
    of the bounds of pi, and the largest distance of the entry check."""
    s_lo, s_hi = amp_inputs()
    pilo, pihi = Fr('3.14159265358979323846'), Fr('3.14159265358979323847')
    c = Fr(493, 1000)
    F = 25
    tot = [[0, 0] for _ in range(F * (F + 1) // 2)]
    tol = ssum = 0
    for j in range(NODES):
        k, vals = ek.rounded(sums[j])
        tol += 3 * 2 ** k
        ssum += 2 ** k
        for i, (m, g1, g2, g3) in enumerate(vals):
            tot[i][0] += (g1 + g2 + g3) * 2 ** k
            tot[i][1] += m * 2 ** k
    centers, eps, i = [], Fr(0), 0
    for a in range(F):
        for b in range(a, F):
            g, m = tot[i]
            i += 1
            K = Fr(22 ** 3, 4 * 304) * (Fr(g, 4 * 22 ** 2 * 2 ** 390) + c * Fr(m, 2 ** 390))
            lo = pilo * Fr(2 ** (2 * WEIGHT_BITS), s_hi[a] * s_hi[b]) * K
            hi = pihi * Fr(2 ** (2 * WEIGHT_BITS), s_lo[a] * s_lo[b]) * K
            e = round((lo + hi) / 2 * 2 ** CENTER_BITS)
            centers.append(e)
            E = Fr(e, 2 ** CENTER_BITS)
            eps = max(eps, abs(lo - E), abs(hi - E))
    return {'center': centers, 'eps': eps, 'tol': tol, 'scaleSum': ssum,
            'sigmaMax': max(Fr(2 ** WEIGHT_BITS, r) for r in s_lo)}


def frozen_module(tag, d, rmax):
    ns, pkg = names(tag)
    assert d['eps'] <= EPS and d['tol'] <= 2 ** TOL_BITS and d['scaleSum'] <= 2 ** SCALE_BITS
    assert d['sigmaMax'] <= SIGMA_MAX and rmax <= R_BITS
    assert EPS + SIGMA_MAX ** 2 * 22 ** 3 * NODE_ERR <= RADIUS
    assert all(abs(e) < 2 ** 55 for e in d['center'])
    text = json.dumps({'center': d['center']}, separators=(',', ':')) + '\n'
    path = f'../../../Computation/Shifted/Data/{tag}/energy-center.json'
    doc = wrap(f'The energy Gram values `σ_a σ_b 4π s³ (gradientNodeSum + c massNodeSum)` of '
               f'the 25 frozen fields of the {tag.lower()} endpoint (`family.frozenField`) with '
               f'the weights `σ_j = 4 κ_j` (the fields are stored at a quarter of their size, '
               f'`κ_j = oddDualWeight j`; `N = 304` nodes in `β`, `P = 301` in `θ`) are within '
               f'`{RADIUS}` of the dyadic centers `frozenEnergyCenter` at `2^-{CENTER_BITS}` '
               f'(**`frozenEnergy_enclosure`**). The centers are stored in '
               f'`Computation/Shifted/Data/{tag}/energy-center.json`; the kernel compares them '
               f'with the checked node sums, read from their packed totals `energyTotalLit`, at '
               f'both ends of the bounds `weightLo`, `weightHi` of the weights and of `piLower`, '
               f'`piUpper`. Written by {SCRIPT}.')
    lean = HEADER + f"""
public import {pkg}.EnergyShards
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.EnergyEnclosure
public import CAS.Numerics.NatLiteral
public import CAS.Numerics.PackedJsonLiteral
public import CAS.Numerics.Tactic
meta import {pkg}.EnergyShards
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.EnergyEnclosure

/-!
# The energy enclosure of the frozen fields of the {tag.lower()} family

{doc}
-/

@[expose] public section

namespace {ns}

open CAS.Numerics FiniteRank Determinant

/-- The stored centers, pairs `a ≤ b` in turn. -/
def energyCenterLit : ℕ :=
  packed_int_literal% 56 325
    (include_str "{path}") "center"

/-- The rounding scales sum to at most `2^{SCALE_BITS}`. -/
theorem scaleSum_le : scaleSum energyShardScaleN ≤ 2 ^ {SCALE_BITS} := by
  decide +kernel

/-- The stored sums fit `2^11` slots of `48` bits. -/
theorem energyShardLitN_lt : ∀ j < {NODES}, energyShardLitN j < 2 ^ (48 * 2 ^ 11) := by
  decide +kernel

/-- The packed totals of the stored values of all nodes. -/
def energyTotalLit : ℕ :=
  nat_literal% (totalPack energyShardScaleN energyShardLitN)

/-- The sum of the rounding scales of the stored values. -/
def energyScaleLit : ℕ :=
  nat_literal% (scaleSum energyShardScaleN)

/-- The stored totals are the totals of the stored values. -/
theorem energyTotalLit_eq : energyTotalLit = totalPack energyShardScaleN energyShardLitN ∧
    energyScaleLit = scaleSum energyShardScaleN := by
  decide +kernel

/-- The stored centers pass the entry check. -/
theorem energyEntries_check (a : Fin 25) : ∀ b < 25, (a : ℕ) ≤ b →
    energyEntryOk weightLo weightHi (1 / 1000000)
      (energyKernelValue (gradTotalOf energyTotalLit energyScaleLit a b)
        (massTotalOf energyTotalLit energyScaleLit a b)) (centerVal energyCenterLit a b) a b := by
  revert a
  cega [batch := 1]

/-- The centers of the energy Gram matrix of the frozen fields. -/
def frozenEnergyCenter : Matrix (Fin 25) (Fin 25) ℝ := fun a b ↦ (centerVal energyCenterLit a b : ℝ)

/-- **The energy enclosure of the frozen fields of the {tag.lower()} family.** -/
theorem frozenEnergy_enclosure (a b : Fin 25) :
    |4 * Eigenvalue.oddDualWeight a * (4 * Eigenvalue.oddDualWeight b) *
        (4 * Real.pi * frozenCandidate.scale ^ 3 *
          ((family.frozenField a).gradientNodeSum (family.frozenField b) 304 301 +
            (Frozen.energyWeight : ℝ) *
              (family.frozenField a).massNodeSum (family.frozenField b) 304 301)) -
        frozenEnergyCenter a b| ≤ {RADIUS} :=
  frozenEnergy_enclosure_of_totals isDataTable (fun _ hj ↦ energyShard_check hj)
    energyShardRadN_le scaleSum_le energyShardLitN_lt energyTotalLit_eq.1
    energyTotalLit_eq.2 energyEntries_check a b

end {ns}
"""
    return text, lean


def outputs(tag, nodes_dir=None):
    out = {}
    fam = ROOT / 'Eigenvalue' / 'Shifted' / tag
    for src in range(3):
        out[fam / 'EnergyData' / f'Rows{src}.lean'] = data_lookup(tag, src)
        for k in range(len(DATA_PARTS[src]) - 1):
            out[fam / 'EnergyData' / f'Rows{src}Part{k}.lean'] = data_rows(tag, src, k)
            out[fam / 'EnergyData' / f'Check{src}Part{k}.lean'] = data_cert(tag, src, k)
    out[fam / 'EnergyData.lean'] = data_table(tag)
    if nodes_dir is not None:
        data = HERE / 'Data' / tag
        sums, rbits = ek.node_sums(nodes_dir)
        for g in range(GROUPS):
            text, ks = ek.shard_json(g, sums)
            out[data / f'energy-shards-{g:02d}.json'] = text
            out[fam / 'EnergyShards' / f'Part{g}.lean'] = shard_cert(tag, g, ks, rbits)
            for j, k in zip(range(*ek.group_range(g)), ks):
                out[fam / 'EnergyNodes' / f'Node{j}.lean'] = node_cert(tag, g, j, k, rbits)
        out[fam / 'EnergyShards.lean'] = shards_stored(tag, rbits)
        text, lean = frozen_module(tag, energy_frozen(sums), max(rbits))
        out[data / 'energy-center.json'] = text
        out[fam / 'EnergyFrozen.lean'] = lean
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--tag', required=True, choices=['Lower', 'Upper'])
    ap.add_argument('--write', action='store_true')
    ap.add_argument('--nodes', help='directory of the node files of the exact mirror')
    args = ap.parse_args()
    bad = 0
    for path, text in outputs(args.tag, args.nodes).items():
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
