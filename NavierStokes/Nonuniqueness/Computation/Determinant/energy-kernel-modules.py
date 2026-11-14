#!/usr/bin/env python3
"""Lean modules of the energy kernel for the 25 stored odd fields.

Parameters (one choice, fixed here): L = 150 angular indices, q = 4L + 1 = 601 slots per row,
angular rows at 2^qK with qK = 64 in slots of W = 496 bits, rows bounded by Kmax = 2^72.

--write writes
  Determinant/Data/EnergyRows<f>.lean          the 150 packed rows of family f < 8, computed
                                               during elaboration from `energyRowPack`;
  Determinant/Certificates/EnergyRows<f>Part<k>.lean
                                               the kernel compares the stored rows of one range of
                                               30 indices with their definition and checks the
                                               bounds 2^72 (entries) and 301 * 2^64 (sum of
                                               absolute values);
  Determinant/Certificates/EnergyRows<f>Part<k>Sub<t>.lean
                                               for the ranges in SUB_PARTS, the same checks on
                                               sub-ranges of 10 indices, which the part module
                                               collects;
  Determinant/Data/EnergyData<src>Part<k>.lean the packed data rows of source src < 3 (301, 302,
                                               301 rows of 25 * 150 slots of 128 bits) from
                                               `Shifted.dataFast Shifted.Zero.family`, about 100
                                               rows per module, and
  Determinant/Data/EnergyData<src>.lean        their lookup;
  Determinant/Certificates/EnergyData<src>Part<k>.lean
                                               the kernel compares the stored data rows of one
                                               range of about 100 rows with `Shifted.dataFast
                                               Shifted.Zero.family` and checks
                                               the bound 2^44 by `dataGuard`.
With --nodes DIR (the node files of energy-kernel-mirror.py) it also writes
  Computation/Determinant/Data/energy-shards-NN.json, Determinant/Certificates/EnergyNodes/Node<j>.lean
  and Determinant/Certificates/EnergyShardsNN.lean
                                               the stored sums of every node (44 bits at 2^k), one
                                               kernel check per node and module, and the checks of
                                               ten nodes collected;
  Determinant/EnergyShardsStored.lean          the lookups of the stored sums, scales and bounds;
  Computation/Determinant/Data/energy-center.json and Determinant/EnergyFrozen.lean
                                               the centers of the frozen-field energy Gram matrix
                                               and its enclosure.
Without --write the script compares the files on disk with the generated text.
"""
import argparse, re, sys, textwrap
from pathlib import Path

HERE = Path(__file__).resolve().parent
DET = HERE.parent.parent / 'Determinant'
W, L, QK, KMAX_BITS = 496, 150, 64, 72
DMAX_BITS = 44
FMAX_MULT = 301
ROW_PARTS = [0, 30, 60, 90, 120, 150]
# Ranges whose kernel check exceeds about 40 s are checked in sub-ranges of 10 indices, one module
# each (families 1 to 4 grow from 13-18 s to 44-79 s per range of 30 in the kernel profile).
SUB_PARTS = {(1, 4): 3, (2, 4): 3, (3, 4): 3, (4, 3): 3, (4, 4): 3}
DATA_ROWS = [301, 302, 301]
DATA_PARTS = {0: [0, 101, 201, 301], 1: [0, 101, 202, 302], 2: [0, 101, 201, 301]}
HEADER = """/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/
module
"""
NS = 'NavierStokes.Nonuniqueness.Determinant'
PKG = 'NavierStokes.Nonuniqueness.Determinant'


ZERO = 'Shifted.dataFast Shifted.Zero.family'
SHIFTED = 'NavierStokes.Nonuniqueness.Eigenvalue.Shifted'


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


def lookup_tree(name, var, n, indent='  '):
    """A balanced `if` tree over the constants `name_0 .. name_(n-1)`: the kernel reads a stored
    row in `log2 n` comparisons."""
    def go(lo, hi, ind):
        if hi - lo == 1:
            return f'{ind}{name}_{lo}'
        mid = (lo + hi) // 2
        return (f'{ind}if {var} < {mid} then\n' + go(lo, mid, ind + '  ') + f'\n{ind}else\n' +
                go(mid, hi, ind + '  '))
    return go(0, n, indent)


def rows_data(f):
    defs = '\n\n'.join(f'/-- Stored row `{l}` of family `{f}`. -/\ndef energyRows{f}_{l} : ℕ :=\n'
                       f'  nat_literal% (energyRowPack {W} {L} {QK} {f} {l})' for l in range(L))
    return HEADER + f"""
public import {PKG}.EnergyRowPack
public import CAS.Numerics.NatLiteral
meta import {PKG}.EnergyRowPack

/-!
# Stored angular rows of the energy kernel, family {f}

The {L} packed rows `energyRowPack {W} {L} {QK} {f} l`, `l < {L}`, of the family `{f}` ({4 * L + 1}
slots of {W} bits), computed during elaboration, and their lookup `energyRows{f}At` by a balanced
tree of comparisons. `Certificates.EnergyRows{f}` compares them with their definition. Written by
`Computation/Determinant/energy-kernel-modules.py`.
-/

@[expose] public section

namespace {NS}

open CAS.Numerics

{defs}

/-- The stored row `l` of family `{f}`. -/
def energyRows{f}At (l : ℕ) : ℕ :=
{lookup_tree(f'energyRows{f}', 'l', L)}

end {NS}
"""



def row_budget(f, k):
    """The heartbeat budget line of a row check: the kernel work of a `cega` check is charged to
    `maxHeartbeats` (LeanPDE 959ba50423), and the rows of the families `1` to `4` from the part `2`
    need about `2.5 * 10^5`."""
    return ('set_option maxHeartbeats 1000000 in\n'
            '-- `cega` charges the kernel evaluation of these rows to the declaration, about `2.5 * 10^5`.\n'
            if 1 <= f <= 4 and k >= 2 else '')

def row_statement(f, k, index):
    lo = ROW_PARTS[k]
    return (f"energyRows{f}At ({lo} + {index}) = energyRowPack {W} {L} {QK} {f} ({lo} + {index}) ∧\n"
            f"      energyRowBound {L} {QK} (2 ^ {KMAX_BITS}) ({FMAX_MULT} * 2 ^ {QK}) {f} "
            f"({lo} + {index}) = true")


def rows_sub_cert(f, k, t):
    lo, hi = ROW_PARTS[k], ROW_PARTS[k + 1]
    a, b = 10 * t, 10 * t + 10
    return HEADER + f"""
public import {PKG}.Data.EnergyRows{f}
public import CAS.Numerics.Tactic
meta import {PKG}.Data.EnergyRows{f}

/-!
# The stored angular rows of family {f}, indices {lo + a} to {lo + b - 1}

Every stored row of family `{f}` in this range is its packed definition, every entry is at most
`2 ^ {KMAX_BITS}` in absolute value and the absolute values sum to at most `{FMAX_MULT} * 2 ^ {QK}`.
Written by `Computation/Determinant/energy-kernel-modules.py`.
-/

@[expose] public section

namespace {NS}

open CAS.Numerics

{row_budget(f, k)}/-- For energy family `{f}` and angular indices `{lo + a} ≤ l < {lo + b}`, the stored rows equal
`energyRowPack` with `601` slots of `496` bits at scale `2^{QK}`. Every integer entry has absolute
value at most `2^{KMAX_BITS}`, and their absolute values sum to at most `{FMAX_MULT} * 2^{QK}`.
The binder `j : Fin {hi - lo}` is relative to `{lo}` and is restricted to `{a} ≤ j.val < {b}`. -/
theorem energyRows{f}_check{k}_sub{t} : ∀ j : Fin {hi - lo}, {a} ≤ j.val → j.val < {b} →
    {row_statement(f, k, 'j')} := by
  cega [fast, batch := 10]

end {NS}
"""


def rows_cert(f, k):
    lo, hi = ROW_PARTS[k], ROW_PARTS[k + 1]
    subs = SUB_PARTS.get((f, k))
    if subs:
        imports = '\n'.join(f'public import {PKG}.Certificates.EnergyRows{f}Part{k}Sub{t}'
                             for t in range(subs))
        cases = []
        for t in range(subs - 1):
            cases.append(f"  by_cases h{t} : j.val < {10 * t + 10}\n"
                         f"  · exact energyRows{f}_check{k}_sub{t} j (by omega) h{t}")
        cases.append(f"  · exact energyRows{f}_check{k}_sub{subs - 1} j (by omega) (by omega)")
        body = '\n'.join(cases)
        return HEADER + f"""
{imports}

/-!
# The stored angular rows of family {f}, indices {lo} to {hi - 1}

Every stored row of family `{f}` in this range is its packed definition, every entry is at most
`2 ^ {KMAX_BITS}` in absolute value and the absolute values sum to at most `{FMAX_MULT} * 2 ^ {QK}`,
collected from the checks of {subs} sub-ranges of 10 indices.
Written by `Computation/Determinant/energy-kernel-modules.py`.
-/

@[expose] public section

namespace {NS}

/-- For energy family `{f}` and angular indices `{lo} ≤ l < {hi}`, the stored rows equal
`energyRowPack` with `601` slots of `496` bits at scale `2^{QK}`. Every integer entry has absolute
value at most `2^{KMAX_BITS}`, and their absolute values sum to at most `{FMAX_MULT} * 2^{QK}`. -/
theorem energyRows{f}_check{k} (j : Fin {hi - lo}) :
    {row_statement(f, k, 'j')} := by
{body}

end {NS}
"""
    return HEADER + f"""
public import {PKG}.Data.EnergyRows{f}
public import CAS.Numerics.Tactic
meta import {PKG}.Data.EnergyRows{f}

/-!
# The stored angular rows of family {f}, indices {lo} to {hi - 1}

Every stored row of family `{f}` in this range is its packed definition, every entry is at most
`2 ^ {KMAX_BITS}` in absolute value and the absolute values sum to at most `{FMAX_MULT} * 2 ^ {QK}`.
Written by `Computation/Determinant/energy-kernel-modules.py`.
-/

@[expose] public section

namespace {NS}

open CAS.Numerics

{row_budget(f, k)}/-- For energy family `{f}` and angular indices `{lo} ≤ l < {hi}`, the stored rows equal
`energyRowPack` with `601` slots of `496` bits at scale `2^{QK}`. Every integer entry has absolute
value at most `2^{KMAX_BITS}`, and their absolute values sum to at most `{FMAX_MULT} * 2^{QK}`. -/
theorem energyRows{f}_check{k} (j : Fin {hi - lo}) :
    energyRows{f}At ({lo} + j) = energyRowPack {W} {L} {QK} {f} ({lo} + j) ∧
      energyRowBound {L} {QK} (2 ^ {KMAX_BITS}) ({FMAX_MULT} * 2 ^ {QK}) {f} ({lo} + j) = true := by
  revert j
  cega [fast, batch := 10]

end {NS}
"""


def data_rows(src, k):
    lo, hi = DATA_PARTS[src][k], DATA_PARTS[src][k + 1]
    defs = '\n\n'.join(f'/-- Stored data row `{m}` of source `{src}`. -/\ndef energyData{src}_{m} : ℕ :=\n'
                       f'  nat_literal% ({ZERO} {src} {m})' for m in range(lo, hi))
    return reflow_doc(HEADER + f"""
public import {SHIFTED}.EnergyData
public import {SHIFTED}.Zero.Family
public import CAS.Numerics.NatLiteral
meta import {SHIFTED}.EnergyData
meta import {SHIFTED}.Zero.Family

/-!
# Stored data rows of the energy kernel, source {src}, rows {lo} to {hi - 1}

The packed rows `{ZERO} {src} m`, `{lo} ≤ m < {hi}`, of the source `{src}` of the 25 stored odd
fields (slot `150 a + l` of 128 bits), computed during elaboration. Written by
`Computation/Determinant/energy-kernel-modules.py`.
-/

@[expose] public section

namespace {NS}

open CAS.Numerics

{defs}

end {NS}
""")


def data_data(src):
    n = DATA_ROWS[src]
    imports = '\n'.join(f'public import {PKG}.Data.EnergyData{src}Part{k}'
                         for k in range(len(DATA_PARTS[src]) - 1))
    return reflow_doc(HEADER + f"""
{imports}

/-!
# Stored data rows of the energy kernel, source {src}

The lookup `energyData{src}At` of the {n} packed rows `{ZERO} {src} m`, `m < {n}`, of the source `{src}`
(`Data.EnergyData{src}Part*`) by a balanced tree of comparisons. `Certificates.EnergyData{src}Part*`
compare them with their definition. Written by `Computation/Determinant/energy-kernel-modules.py`.
-/

@[expose] public section

namespace {NS}

/-- The stored data row `m` of source `{src}`. -/
def energyData{src}At (m : ℕ) : ℕ :=
{lookup_tree(f'energyData{src}', 'm', n)}

end {NS}
""")


def data_cert(src, k):
    lo, hi = DATA_PARTS[src][k], DATA_PARTS[src][k + 1]
    return reflow_doc(HEADER + f"""
public import {PKG}.Data.EnergyData{src}
public import CAS.Numerics.Tactic
meta import {PKG}.Data.EnergyData{src}

/-!
# The stored data rows of source {src}, rows {lo} to {hi - 1}

Every stored data row of source `{src}` in this range is `{ZERO}` and passes the bound check
`dataGuard` (every entry at most `2 ^ {DMAX_BITS}` in absolute value). Written by
`Computation/Determinant/energy-kernel-modules.py`.
-/

@[expose] public section

namespace {NS}

open CAS.Numerics

/-- For data source `{src}` and rows `{lo} ≤ m < {hi}`, the stored rows agree with
`Shifted.dataFast Shifted.Zero.family {src} m` and satisfy `dataGuard`: adding the `2^{DMAX_BITS}`
slot offset leaves guard bits `45` through `127` equal to the top bit in every `128`-bit slot.
Each row contains `25 * 150` slots, indexed by the field and angular index. -/
theorem energyData{src}_check{k} (j : Fin {hi - lo}) :
    energyData{src}At ({lo} + j) = {ZERO} {src} ({lo} + j) ∧
      dataGuard (energyData{src}At ({lo} + j)) = true := by
  revert j
  cega [fast, batch := 10]

end {NS}
""")


NODES = 305
SHARD_GROUP = 10
SHARD_R_BITS = 342
STORED_BITS = 44
GROUPS = (NODES + SHARD_GROUP - 1) // SHARD_GROUP


def node_sums(nodes_dir):
    """Exact weighted sums of every node and pair, from the node files of the exact mirror."""
    import json
    F = 25
    out, rbits = [], []
    for j in range(NODES):
        d = json.load(open(Path(nodes_dir) / f'n{j:03d}.json'))
        rbits.append(max(SHARD_R_BITS, int(d['selfGramMax']).bit_length()))
        acc = {(x[0], x[1]): tuple(int(v) for v in x[2:]) for x in d['pairs']}
        assert all(len(v) == 4 for v in acc.values())
        out.append([acc[(a, b)] for a in range(F) for b in range(a, F)])
    return out, rbits


def rounded(vals):
    bits = max(abs(x).bit_length() for v in vals for x in v)
    k = max(0, bits - STORED_BITS)
    half = (1 << (k - 1)) if k else 0
    return k, [tuple((x + half) >> k for x in v) for v in vals]


def group_range(g):
    return SHARD_GROUP * g, min(NODES, SHARD_GROUP * (g + 1))


def shard_json(g, sums):
    import json
    lo, hi = group_range(g)
    data, ks = {}, []
    for j in range(lo, hi):
        k, vals = rounded(sums[j])
        ks.append(k)
        data[f'n{j:03d}'] = [x for pair in vals for x in pair]
    return json.dumps(data, separators=(',', ':')) + '\n', ks


def if_tree(var, leaves, indent):
    def go(lo, hi, ind):
        if hi - lo == 1:
            return f'{ind}{leaves[lo]}'
        mid = (lo + hi) // 2
        return (f'{ind}if {var} < {mid} then\n' + go(lo, mid, ind + '  ') + f'\n{ind}else\n' +
                go(mid, hi, ind + '  '))
    return go(0, len(leaves), indent)


def node_cert(g, j, k, rbits):
    lo, hi = group_range(g)
    special = any(rbits[i] != SHARD_R_BITS for i in range(lo, hi))
    rad = f'(2 ^ {rbits[j]})' if special else 'energyShardR'
    path = f'../../../Computation/Determinant/Data/energy-shards-{g:02d}.json'
    n = 4 * 25 * 26 // 2
    checks = '\n\n'.join(f"""/-- At node `{j}`, energy program group `{g}` has signed self-Gram values at most
`{rad}`. For each of the `325` pairs `a ≤ b < 25`, its trapezoid-weighted Gram sum differs
from `2^{k}` times the stored `48`-bit signed value by at most `2^{k}`. -/
theorem energyShard{j}_check{g} :
    storedEnergyKernel.groupCheck (energyGroup {g}) {j} {rad} {k}
      (energyStoredGroup energyShardLit{j} {g}) = true := by
  decide +kernel""" for g in range(4))
    return HEADER + f"""
public import {PKG}.EnergyStoredKernel
public import CAS.Numerics.PackedJsonLiteral

/-!
# Energy shard: node {j}

At the node `{j}` the weighted Gram values of every pair of stored odd fields in each of the four
program groups (`energyGroup`) are within `2^{k}` of `2^{k}` times the stored values, and every row
has square sum at most `2^{rbits[j]}`. The stored values are the signed slots of {STORED_BITS + 4}
bits of one literal (`Computation/Determinant/Data/energy-shards-{g:02d}.json`, the four groups of
the pairs `a ≤ b` in turn). One kernel check per group, in sequence, so that the kernel holds the
rows of one group at a time. Written by `Computation/Determinant/energy-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace {NS}

open CAS.Numerics

/-- The stored sums of node `{j}`. -/
def energyShardLit{j} : ℕ :=
  packed_int_literal% {STORED_BITS + 4} {n}
    (include_str "{path}") "n{j:03d}"

{checks}

end {NS}
"""


def shard_cert(g, ks, rbits):
    lo, hi = group_range(g)
    special = any(rbits[j] != SHARD_R_BITS for j in range(lo, hi))
    imports = '\n'.join(f'public import {PKG}.Certificates.EnergyNodes.Node{j}' for j in range(lo, hi))
    lits = [f'energyShardLit{j}' for j in range(lo, hi)]
    scales = [str(k) for k in ks]
    cases = '\n'.join(f'  · intro c hc\n    interval_cases c\n' +
                      '\n'.join(f'    · exact energyShard{j}_check{c}' for c in range(4))
                      for j in range(lo, hi))
    radR = 'energyShardR'
    raddef = ''
    if special:
        radR = f'(energyShardRadG{g} i)'
        raddef = (f"""/-- The bound of the square sums at node `{lo} + i`. -/
def energyShardRadG{g} (i : ℕ) : ℕ :=
{if_tree('i', [f'2 ^ {rbits[j]}' for j in range(lo, hi)], '  ')}

""")
    sqline = (f"`2^{SHARD_R_BITS}`" if not special else
              f"`2^{SHARD_R_BITS}` to `2^{max(rbits[lo:hi])}`")
    return HEADER + f"""
{imports}

/-!
# Energy shards: nodes {lo} to {hi - 1}

The checks of the nodes {lo} to {hi - 1} (`Certificates/EnergyNodes/Node{lo}` to `Node{hi - 1}`,
four kernel checks each) in one statement: at each node the weighted Gram values of every pair of
stored odd fields in each program group are within `2^k` of `2^k` times the stored values and
every row has square sum at most {sqline}. Written by
`Computation/Determinant/energy-kernel-modules.py`.
-/

@[expose] public section

namespace {NS}

open CAS.Numerics

/-- The stored sums of node `{lo} + i`. -/
def energyShardLitG{g} (i : ℕ) : ℕ :=
{if_tree('i', lits, '  ')}

/-- The scale of the stored sums of node `{lo} + i`. -/
def energyShardScaleG{g} (i : ℕ) : ℕ :=
{if_tree('i', scales, '  ')}

{raddef}/-- For `i < {hi - lo}`, the four energy program groups at global node `{lo} + i`
(nodes `{lo} ≤ j < {hi}`) have signed self-Gram values at most `{radR}`.
Each of the `325` weighted pair sums differs from its stored value times
`2^(energyShardScaleG{g} i)` by at most that same scale.
The index `{g}` labels the node shard; `c < 4` labels a program group. -/
theorem energyShards{g}_check {{i : ℕ}} (hi : i < {hi - lo}) :
    ∀ c < 4, storedEnergyKernel.groupCheck (energyGroup c) ({lo} + i) {radR}
      (energyShardScaleG{g} i) (energyStoredGroup (energyShardLitG{g} i) c) = true := by
  interval_cases i
{cases}

end {NS}
"""


def shards_stored(rbits):
    imports = '\n'.join(f'public import {PKG}.Certificates.EnergyShards{g}' for g in range(GROUPS))
    special = [any(rbits[j] != SHARD_R_BITS for j in range(*group_range(g))) for g in range(GROUPS)]
    last = GROUPS - 1
    def arms(fn):
        return '\n'.join(f'  | {g} => {fn(g)}' for g in range(GROUPS - 1)) + f'\n  | _ => {fn(last)}'
    lits = arms(lambda g: f'energyShardLitG{g} (j % {SHARD_GROUP})')
    scales = arms(lambda g: f'energyShardScaleG{g} (j % {SHARD_GROUP})')
    rads = arms(lambda g: f'energyShardRadG{g} (j % {SHARD_GROUP})' if special[g] else 'energyShardR')
    cases = '\n'.join(f'  · have := energyShards{g}_check (show j % {SHARD_GROUP} < '
                       f'{group_range(g)[1] - group_range(g)[0]} by omega)\n'
                       f'    rwa [show {group_range(g)[0]} + j % {SHARD_GROUP} = j by omega] at this'
                       for g in range(GROUPS))
    rmax = max(rbits)
    return HEADER + f"""
{imports}

/-!
# The energy shards

The stored sums of the node `j ≤ {NODES - 1}` (`energyShardLitN j`, at the scale
`2^(energyShardScaleN j)`), the bound `energyShardRadN j ≤ 2^{rmax}` of the square sums of its rows,
and the check of every node (`energyShard_check`). Written by
`Computation/Determinant/energy-kernel-modules.py`.
-/

@[expose] public section

namespace {NS}

open CAS.Numerics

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

/-- The signed self-Gram bounds assigned to all `{NODES}` stored energy nodes are at most
`2^{rmax}`. -/
theorem energyShardRadN_le : ∀ j < {NODES}, energyShardRadN j ≤ 2 ^ {rmax} := by
  decide +kernel

/-- At every energy node `j < {NODES}`, all four program groups have signed self-Gram values
at most `energyShardRadN j`. Each of the `325` weighted pair sums differs from the decoded
`48`-bit stored value times `2^(energyShardScaleN j)` by at most that same scale. -/
theorem energyShard_check {{j : ℕ}} (hj : j < {NODES}) :
    ∀ c < 4, storedEnergyKernel.groupCheck (energyGroup c) j (energyShardRadN j)
      (energyShardScaleN j) (energyStoredGroup (energyShardLitN j) c) = true := by
  unfold energyShardLitN energyShardScaleN energyShardRadN
  have hg : j / {SHARD_GROUP} < {GROUPS} := by omega
  interval_cases hq : j / {SHARD_GROUP}
{cases}

end {NS}
"""

CENTER_BITS = 30
SQRT_BITS = 40


def energy_frozen(sums):
    """The enclosure data of the frozen energy Gram matrix: square-root bounds of the capture
    eigenvalues, the dyadic centers at 2^-30 (pairs a <= b), the radius terms."""
    import json
    from fractions import Fraction as Fr
    from math import isqrt
    import mpmath
    mpmath.mp.dps = 60
    F = 25
    grid = json.load(open(HERE.parent.parent / 'Ball' / 'Data' / 'Eigenvectors' / 'grid.json'))
    mu = [(1 - Fr(1, 2 ** 12)) * Fr(int(x), 2 ** 96) for x in grid['eig_val_odd']]
    lo = []
    for m in mu:
        r = isqrt(m.numerator * 2 ** (2 * SQRT_BITS) // m.denominator)
        while Fr(r + 1, 2 ** SQRT_BITS) ** 2 <= m: r += 1
        while Fr(r, 2 ** SQRT_BITS) ** 2 > m: r -= 1
        assert Fr(r, 2 ** SQRT_BITS) ** 2 <= m <= Fr(r + 1, 2 ** SQRT_BITS) ** 2
        lo.append(r)
    ks = []; G = {}; Mt = {}
    tot = [[0, 0] for _ in range(F * (F + 1) // 2)]
    tol = 0
    ssum = 0
    for j in range(NODES):
        k, vals = rounded(sums[j])
        tol += 3 * 2 ** k; ssum += 2 ** k
        for i, (m, g1, g2, g3) in enumerate(vals):
            tot[i][0] += (g1 + g2 + g3) * 2 ** k; tot[i][1] += m * 2 ** k
    c = Fr(493, 1000)
    pilo, pihi = Fr('3.14159265358979323846'), Fr('3.14159265358979323847')
    centers, eps = [], Fr(0)
    i = 0
    for a in range(F):
        for b in range(a, F):
            g, m = tot[i]; i += 1
            K = Fr(22 ** 3, 4 * 304) * (Fr(g, 4 * 22 ** 2 * 2 ** 390) + c * Fr(m, 2 ** 390))
            x = mpmath.pi / mpmath.sqrt(mpmath.mpf(mu[a].numerator) / mu[a].denominator) / \
                mpmath.sqrt(mpmath.mpf(mu[b].numerator) / mu[b].denominator) * \
                (mpmath.mpf(K.numerator) / K.denominator)
            e = int(mpmath.nint(x * 2 ** CENTER_BITS))
            centers.append(e)
            E = Fr(e, 2 ** CENTER_BITS)
            l1 = pilo / (Fr(lo[a] + 1, 2 ** SQRT_BITS) * Fr(lo[b] + 1, 2 ** SQRT_BITS)) * K
            h1 = pihi / (Fr(lo[a], 2 ** SQRT_BITS) * Fr(lo[b], 2 ** SQRT_BITS)) * K
            eps = max(eps, abs(l1 - E), abs(h1 - E))
    assert ssum <= 2 ** SCALE_BITS
    return {'sqrtLo': lo, 'center': centers, 'eps': eps, 'tol': tol,
            'sigmaMax': max(Fr(2 ** SQRT_BITS, r) for r in lo)}


EPS_DEN = 10 ** 6
SIGMA_MAX = '14457 / 10000'
TOL_BITS = 374
SCALE_BITS = 372
NODE_ERR = '204 / 10000'
RADIUS = 460


def frozen_module(d, rmax):
    import json
    from fractions import Fraction as Fr
    assert d['eps'] <= Fr(1, EPS_DEN) and d['tol'] <= 2 ** TOL_BITS
    assert d['sigmaMax'] <= Fr(14457, 10000)
    assert Fr(1, EPS_DEN) + Fr(14457, 10000) ** 2 * 22 ** 3 * Fr(204, 10000) <= RADIUS
    from math import isqrt
    xb = isqrt(601 * 2 ** (rmax - 326)) + 1
    assert 601 * 2 ** rmax <= xb ** 2 * 2 ** 326
    text = json.dumps({'center': d['center']}, separators=(',', ':')) + '\n'
    nums = ', '.join(map(str, d['sqrtLo']))
    lines, cur = [], '  ['
    for it in nums.split(', '):
        if len(cur) + len(it) + 2 > 98:
            lines.append(cur.rstrip())
            cur = '   '
        cur += it + ', '
    sq = '\n'.join(lines + [cur.rstrip(', ') + ']'])
    path = '../Computation/Determinant/Data/energy-center.json'
    lean = HEADER + f"""
public import {PKG}.EnergyShardsStored
public import {PKG}.EnergyStoredEnclosure
public import CAS.Numerics.NatLiteral
public import CAS.Numerics.PackedJsonLiteral
public import CAS.Numerics.Tactic
meta import {PKG}.EnergyShardsStored
meta import {PKG}.EnergyStoredEnclosure

/-!
# The stored energy data of the frozen odd fields

The checked data of the energy enclosure of the frozen odd fields: rational bounds
`[capSqrtLo j, capSqrtHi j]` of `√μ_j` at `2^-{SQRT_BITS}` (`capSqrt_check`, `capSqrt_pos`), the dyadic
centers `energyCenterVal` at `2^-{CENTER_BITS}`, stored in `Computation/Determinant/Data/energy-center.json`,
and their matrix `frozenEnergyCenter`, the totals of the checked node sums read from one packed
number (`energyTotalLit`, `gradTotal_eq_fast`, `massTotal_eq_fast`), the entry checks of the
centers (`energyEntries_check`) and the bound `storedNodeErr (2^{rmax}) (2^{TOL_BITS}) ≤ 0.0204`
(`storedNodeErr_le`). With the energy enclosure of a family they give
`Determinant.frozenEnergy_enclosure` (`Eigenvalue/Shifted/Zero/Energy`). Written by
`Computation/Determinant/energy-kernel-modules.py`.
-/

@[expose] public section

namespace {NS}

open CAS.Numerics FiniteRank

/-- The numerators of the lower bounds of `√μ_j` at `2^-{SQRT_BITS}`. -/
def capSqrtLoNum : List ℕ :=
{sq}

/-- A lower bound of `√μ_a`. -/
def capSqrtLo (a : ℕ) : ℚ := (capSqrtLoNum.getD a 0 : ℚ) / ((2 ^ {SQRT_BITS} : ℕ) : ℚ)

/-- An upper bound of `√μ_a`. -/
def capSqrtHi (a : ℕ) : ℚ := ((capSqrtLoNum.getD a 0 + 1 : ℕ) : ℚ) / ((2 ^ {SQRT_BITS} : ℕ) : ℚ)

/-- The bounds bracket the square roots: `capSqrtLo j ^ 2 ≤ μ_j ≤ capSqrtHi j ^ 2`. -/
theorem capSqrt_check : ∀ j : Fin 25, capSqrtLo j ^ 2 ≤ Ball.oddCaptureEigenvalueRat j ∧
    Ball.oddCaptureEigenvalueRat j ≤ capSqrtHi j ^ 2 := by
  decide +kernel

/-- The bounds are positive and `1 / capSqrtLo a ≤ 1.4457`. -/
theorem capSqrt_pos : ∀ a < 25, 0 < capSqrtLo a ∧ 0 < capSqrtHi a ∧
    1 / capSqrtLo a ≤ {SIGMA_MAX} := by
  decide +kernel

/-- The stored centers, pairs `a ≤ b` in turn. -/
def energyCenterLit : ℕ :=
  packed_int_literal% 56 325
    (include_str "{path}") "center"

/-- The center of the pair `(a, b)`. -/
def energyCenterVal (a b : ℕ) : ℚ :=
  (signedSlot 56 (pairIndex (min a b) (max a b)) energyCenterLit : ℚ) / ((2 ^ {CENTER_BITS} : ℕ) : ℚ)

/-- The centers are symmetric in the pair. -/
theorem energyCenterVal_symm (a b : ℕ) : energyCenterVal a b = energyCenterVal b a := by
  unfold energyCenterVal
  rw [min_comm, max_comm]

/-- The rounding tolerance of the stored node values is at most `2^{TOL_BITS}`. -/
theorem shardTol_le : shardTol energyShardScaleN ≤ 2 ^ {TOL_BITS} := by
  decide +kernel

/-- The rounding scales of the stored node values sum to at most `2^{SCALE_BITS}`. -/
theorem scaleSum_le : scaleSum energyShardScaleN ≤ 2 ^ {SCALE_BITS} := by
  decide +kernel

/-- The stored node literals fit `2^11` slots of `48` bits. -/
theorem energyShardLitN_lt : ∀ j < {NODES}, energyShardLitN j < 2 ^ (48 * 2 ^ 11) := by
  decide +kernel

/-- The packed totals of the stored values of all nodes. -/
def energyTotalLit : ℕ :=
  nat_literal% (totalPack energyShardScaleN energyShardLitN)

/-- The sum of the rounding scales of the stored values. -/
def energyScaleLit : ℕ :=
  nat_literal% (scaleSum energyShardScaleN)

/-- The packed totals and the sum of the scales are those of the stored node values. -/
theorem energyTotalLit_eq : energyTotalLit = totalPack energyShardScaleN energyShardLitN ∧
    energyScaleLit = scaleSum energyShardScaleN := by
  decide +kernel

/-- The total of group `g` read from the packed totals. -/
def groupTotalFast (g a b : ℕ) : ℤ :=
  (slot 424 (4 * pairIndex a b + g) energyTotalLit : ℤ) - ((2 ^ 47 * energyScaleLit : ℕ) : ℤ)

/-- `gradTotal` read from the packed totals. -/
def gradTotalFast (a b : ℕ) : ℤ :=
  groupTotalFast 1 a b + groupTotalFast 2 a b + groupTotalFast 3 a b

/-- `massTotal` read from the packed totals. -/
def massTotalFast (a b : ℕ) : ℤ := groupTotalFast 0 a b

/-- The total of the group `g` of a pair is read from the packed totals. -/
private theorem groupTotal_eq_fast {{g : ℕ}} (hg : g < 4) {{a b : ℕ}} (hb : b < 25) :
    groupTotal energyShardScaleN energyShardLitN g a b = groupTotalFast g a b := by
  rw [groupTotal_eq_totalPack energyShardLitN_lt scaleSum_le hg hb, groupTotalFast,
    energyTotalLit_eq.1, energyTotalLit_eq.2]
  push_cast
  rfl

/-- The gradient total of a pair is read from the packed totals. -/
theorem gradTotal_eq_fast {{a b : ℕ}} (hb : b < 25) :
    gradTotal energyShardScaleN energyShardLitN a b = gradTotalFast a b := by
  rw [gradTotal, gradTotalFast, groupTotal_eq_fast (by norm_num) hb,
    groupTotal_eq_fast (by norm_num) hb, groupTotal_eq_fast (by norm_num) hb]

/-- The mass total of a pair is read from the packed totals. -/
theorem massTotal_eq_fast {{a b : ℕ}} (hb : b < 25) :
    massTotal energyShardScaleN energyShardLitN a b = massTotalFast a b := by
  rw [massTotal, massTotalFast, groupTotal_eq_fast (by norm_num) hb]

/-- Every center passes the entry check against the totals of its pair, within `10^-6`. -/
theorem energyEntries_check (a : Fin 25) : ∀ b < 25, (a : ℕ) ≤ b →
    energyEntryOk capSqrtLo capSqrtHi (1 / {EPS_DEN})
      (energyKernelValue (gradTotalFast a b) (massTotalFast a b)) (energyCenterVal a b) a b := by
  revert a
  cega [batch := 1]

set_option exponentiation.threshold 1000 in
/-- The node error at square sums `2^{rmax}` and rounding tolerance `2^{TOL_BITS}` is at most
`0.0204`. -/
theorem storedNodeErr_le : storedNodeErr (2 ^ {rmax}) (2 ^ {TOL_BITS}) ≤ {NODE_ERR} := by
  have hX : √(601 * 2 ^ {rmax}) / 2 ^ 163 ≤ ({xb} : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    calc √(601 * 2 ^ {rmax}) ≤ √(({xb} * 2 ^ 163) ^ 2) := Real.sqrt_le_sqrt (by norm_num)
      _ = _ := Real.sqrt_sq (by positivity)
  have hX0 : (0 : ℝ) ≤ √(601 * 2 ^ {rmax}) / 2 ^ 163 := by positivity
  have hXE : (0 : ℝ) ≤ storedXiErr := by unfold storedXiErr; positivity
  have hg : gramErr (√(601 * 2 ^ {rmax}) / 2 ^ 163) storedXiErr (1 / 2 ^ 64) ≤
      gramErr {xb} storedXiErr (1 / 2 ^ 64) := by
    unfold gramErr
    gcongr
  have hpi := Real.pi_lt_d20
  have hpi0 := Real.pi_pos
  unfold storedNodeErr
  have hg0 : 0 ≤ gramErr (√(601 * 2 ^ {rmax}) / 2 ^ 163) storedXiErr (1 / 2 ^ 64) := by
    unfold gramErr; positivity
  calc _ ≤ 3.14159265358979323847 / 2 * (27 / (4 * 22 ^ 2) + 3 * (Frozen.energyWeight : ℝ)) *
          gramErr {xb} storedXiErr (1 / 2 ^ 64) +
        3.14159265358979323847 / (4 * 304) * (1 / (4 * 22 ^ 2) + (Frozen.energyWeight : ℝ)) *
          ((2 : ℝ) ^ {TOL_BITS}) / 2 ^ 390 := by
        have hc : (0 : ℝ) ≤ Frozen.energyWeight := by norm_num [Frozen.energyWeight]
        gcongr
    _ ≤ _ := by norm_num [gramErr, storedXiErr, Frozen.energyWeight]

/-- The centers of the energy Gram matrix of the frozen odd fields. -/
def frozenEnergyCenter : Matrix (Fin 25) (Fin 25) ℝ := fun a b ↦ (energyCenterVal a b : ℝ)

end {NS}
"""
    return text, lean


def outputs(nodes_dir=None):
    out = {}
    for f in range(8):
        out[DET / 'Data' / f'EnergyRows{f}.lean'] = rows_data(f)
        for k in range(len(ROW_PARTS) - 1):
            out[DET / 'Certificates' / f'EnergyRows{f}Part{k}.lean'] = rows_cert(f, k)
            for t in range(SUB_PARTS.get((f, k), 0)):
                out[DET / 'Certificates' / f'EnergyRows{f}Part{k}Sub{t}.lean'] = \
                    rows_sub_cert(f, k, t)
    for src in range(3):
        out[DET / 'Data' / f'EnergyData{src}.lean'] = data_data(src)
        for k in range(len(DATA_PARTS[src]) - 1):
            out[DET / 'Data' / f'EnergyData{src}Part{k}.lean'] = data_rows(src, k)
        for k in range(len(DATA_PARTS[src]) - 1):
            out[DET / 'Certificates' / f'EnergyData{src}Part{k}.lean'] = data_cert(src, k)
    if nodes_dir is not None:
        sums, rbits = node_sums(nodes_dir)
        for g in range(GROUPS):
            text, ks = shard_json(g, sums)
            out[HERE / 'Data' / f'energy-shards-{g:02d}.json'] = text
            out[DET / 'Certificates' / f'EnergyShards{g}.lean'] = shard_cert(g, ks, rbits)
            for j, k in zip(range(*group_range(g)), ks):
                out[DET / 'Certificates' / 'EnergyNodes' / f'Node{j}.lean'] = node_cert(g, j, k, rbits)
        out[DET / 'EnergyShardsStored.lean'] = shards_stored(rbits)
        text, lean = frozen_module(energy_frozen(sums), max(rbits))
        out[HERE / 'Data' / 'energy-center.json'] = text
        out[DET / 'EnergyFrozen.lean'] = lean
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--write', action='store_true')
    ap.add_argument('--nodes', help='directory of the node files of the exact mirror')
    args = ap.parse_args()
    bad = 0
    for path, text in outputs(args.nodes).items():
        if args.write:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text)
        elif not path.exists() or path.read_text() != text:
            print('differs:', path.relative_to(HERE.parent.parent)); bad += 1
    if not args.write:
        print('all modules match' if not bad else f'{bad} modules differ')
    sys.exit(1 if bad else 0)


if __name__ == '__main__':
    main()
