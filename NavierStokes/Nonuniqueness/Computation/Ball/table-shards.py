#!/usr/bin/env python3
"""Generate the modules of the table kernel against the tables P of the residual splits.

Each node is one command of the sector's NODES module (`even_table_node`, `odd_table_node`,
`vel_cross_node`), which writes the output of the kernel at node i of panel p as a precomputed
literal (`precomputed%`), its kernel check and its flag. Every module is written through
`mark` of scripts/precomputed.py, which gives the node commands and the panel and total literals
the size and hash of their data files under NavierStokes/Nonuniqueness/Data/ (`0 0x0` before
`scripts/precomputed.py write` has written them).

Every node module holds eight nodes, QGram/{Sec}Table/P{p}G{g}.lean with the nodes 8g, ..., 8g + 7
of panel p, and is checked with `Elab.async false`, so that the nodes are checked one after the
other and the memory of a module is that of one node: in the kernel profile about 65 s and 5.6 GB
for an even module, 52 s and 4.3 GB for an odd one and 80 to 87 s and 4.7 to 5.3 GB for a cross
one, against about 15 s and 6.4 GB for one even node in a module of its own. Even sector (tables
`evenTableRows` of the intermediate fields): the check of a node includes the coefficient bound
`evenTabAbsOk` of the tables. Odd sector: the frozen tables `oddBallTables`. Then
{Sec}Table/Panel{p}.lean (the flags and the sum of the pair rows with the node weights over the 32
nodes of the panel) and QGram/{Sec}TableTotal.lean (the sum over the 40 panels).

Cross sector `vel` (the odd fields against the frozen velocities of a kernel `K`, on the scaled
entry and velocity rows `velQ`, `velPhi K`): QGram/VelCross/P{p}G{g}.lean, eight nodes per module
as above, its panels and QGram/VelCrossTotal.lean, with the 1250 pair slots widened
by `pairsWide1250`, for the stored odd fields (`K = residualKernel`). With `--family TAG` (`Lower`,
`Upper`) the same modules for the fields of a shifted family (`K = Shifted.TAG.velKernel`) in
Eigenvalue/Shifted/TAG/VelCross/ and Eigenvalue/Shifted/TAG/VelCrossTotal.lean, in the namespace
`Shifted.TAG`.

Usage (from the repository root; optional panel numbers, all 40 by default):
  python3 NavierStokes/Nonuniqueness/Computation/Ball/table-shards.py even|odd|vel [p ...]
  python3 NavierStokes/Nonuniqueness/Computation/Ball/table-shards.py vel --family TAG [p ...]
"""
import importlib.util, os, sys
from pathlib import Path
_spec = importlib.util.spec_from_file_location(
    'precomputed', Path(__file__).resolve().parents[4] / 'scripts' / 'precomputed.py')
precomputed = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(precomputed)

def write(path, src):
    """Write the module `path` (relative to the repository root) in its precomputed% form."""
    module = os.path.splitext(path)[0].replace('/', '.')
    open(path, 'w').write(precomputed.mark(src, module))

args = sys.argv[1:]
FAMILY = None
if '--family' in args:
    k = args.index('--family')
    FAMILY = args[k + 1]
    del args[k:k + 2]
ROOT = 'NavierStokes/Nonuniqueness/Ball/QGram'
B = 'NavierStokes.Nonuniqueness.Ball.QGram'
HDR = """/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

"""
sec = args[0]
assert FAMILY is None or sec == 'vel'
Sec = sec.capitalize()
n = 19 if sec == 'even' else 25
N = 1257 if sec == 'even' else 1260
NP2 = 1250 if sec == 'vel' else n * (n + 1)
DIR = 'VelCross' if sec == 'vel' else f'{Sec}Table'
NAME = 'velCross' if sec == 'vel' else f'{sec}Tab'
NODES = 'VelCrossNodes' if sec == 'vel' else f'{Sec}TableNodes'
TOTAL = 'VelCrossTotal' if sec == 'vel' else f'{Sec}TableTotal'
GN = 'Odd' if sec == 'vel' else Sec
FLAGN = '2 * (25 * 25)' if sec == 'vel' else f'{n} * ({n} + 1)'
WIDE = 'pairsWide1250' if sec == 'vel' else f'pairsWide {NP2}'
# the kernel argument of the cross sector, and where its modules live
KER = ('velKernel' if FAMILY else 'residualKernel') if sec == 'vel' else ''
OUT_ROOT = f'NavierStokes/Nonuniqueness/Eigenvalue/Shifted/{FAMILY}' if FAMILY else ROOT
OUT_MOD = f'NavierStokes.Nonuniqueness.Eigenvalue.Shifted.{FAMILY}' if FAMILY else B
NS = f'NavierStokes.Nonuniqueness.Shifted.{FAMILY}' if FAMILY else 'NavierStokes.Nonuniqueness.Ball'
KIMP = (f"public import {OUT_MOD}.VelKernel\npublic meta import {OUT_MOD}.VelKernel\n"
        if FAMILY else "")
KOPEN = (("\nopen NavierStokes.Nonuniqueness.Ball" if FAMILY
          else "\nopen NavierStokes.Nonuniqueness.Determinant (residualKernel)")
         if sec == 'vel' else "")
OUTF = f'{NAME}Out {KER}' if KER else f'{NAME}Out'
PSUM = f'{NAME}PanelSum {KER}' if KER else f'{NAME}PanelSum'
DEV = f'{OUT_ROOT}/{DIR}'
os.makedirs(DEV, exist_ok=True)
panels = [int(x) for x in args[1:]] if len(args) > 1 else range(40)
# the nodes of a module, checked one after the other (`Elab.async false`)
PER = 8
KTITLE = ('The cross kernel against the frozen velocities' if sec == 'vel' else
          f'The {sec} table kernel')
if FAMILY:
    KTITLE += f' of the {FAMILY.lower()} family'

def stmt(head, body):
    """`theorem head : body := by` on one line, or with the statement on the next line when the
    line would exceed 100 characters."""
    one = f"theorem {head} : {body} := by"
    return one if len(one) <= 100 else f"theorem {head} :\n    {body} := by"

def mod_name(p, i):
    return f'P{p}G{i // PER}'

OPEN = {'even': "open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)",
        'odd': "open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)",
        'vel': ("open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)" + KOPEN
                if FAMILY else
                "open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)")
        }[sec]

CMD = {'even': 'even_table_node', 'odd': 'odd_table_node', 'vel': 'vel_cross_node'}[sec]

def node_decls(p, i):
    # the declarations themselves are written by the command, defined in the NODES module
    return f"\n{CMD} {KER + ' ' if KER else ''}{p} {i}\n"

for p in panels:
    for q in range(32 // PER):
        nodes = list(range(PER * q, PER * q + PER))
        fam = (f"the {FAMILY.lower()} family's frozen velocities" if FAMILY
               else "the frozen velocities")
        what_k = {'even': 'The even table kernel',
                  'odd': 'The odd table kernel',
                  'vel': f'The cross kernel against {fam}'}[sec]
        title = f"# {what_k} at nodes `{nodes[0]}` to `{nodes[-1]}` of panel `{p}`"
        what = (f"The `{CMD}` command{'s' if PER > 1 else ''} of `{NODES}`, written by "
                f"`Computation/Ball/table-shards.py`.")
        src = HDR + f"""public import {B}.{NODES}
public import {B}.Nodes.{GN}P{p}
public import CAS.Numerics.ComputedLiteral
public meta import {B}.{NODES}
public meta import {B}.Nodes.{GN}P{p}
{KIMP}
/-!
{title}

{what}
-/

@[expose] public section

set_option Elab.async false

namespace {NS}

open CAS.Numerics
{OPEN}
""" + "".join(node_decls(p, i) for i in nodes) + f"\nend {NS}\n"
        write(os.path.join(DEV, f'{mod_name(p, nodes[0])}.lean'), src)

for p in panels:
    mods = [mod_name(p, i) for i in range(0, 32, PER)]
    imps = "".join(f"public import {OUT_MOD}.{DIR}.{m}\n" for m in mods) + \
        "".join(f"public meta import {OUT_MOD}.{DIR}.{m}\n" for m in mods)
    flags = ",\n    ".join(", ".join(f"{NAME}FlagP{p}N{i}" for i in range(r, r + 4))
                            for r in range(0, 32, 4))
    terms = "\n      ".join(f"(gramNodeWeight {p} {i} : ℤ) * {WIDE} {NAME}LitP{p}N{i} +"
                           for i in range(32))
    eqs = (f"(evenTabP{p}N{{i}}).1" if sec == 'even' else f"{NAME}P{p}N{{i}}")
    rws = ",\n    ".join(", ".join(eqs.format(i=i) for i in range(r, r + 4)) for r in range(0, 32, 4))
    absthm = ""
    if sec == 'even':
        absk = ",\n    ".join(", ".join(f"(evenTabP{p}N{i}).2" for i in range(r, r + 4))
                               for r in range(0, 32, 4))
        absthm = f"""
/-- At all `32` nodes of panel `{p}`, each component of every one of the `19` intermediate
tables has coefficient sum at most `2^51`, as checked by `evenTabAbsOk`. -/
theorem evenTabAbsP{p} : ∀ i < 32, evenTabAbsOk {p} i = true := by
  intro i hi
  interval_cases i
  exacts [{absk}]
"""
    absdoc = " and the coefficient bounds" if sec == 'even' else ""
    src = HDR + imps + f"""
/-!
# {KTITLE} on panel `{p}`

The flags{absdoc} of the `32` nodes of panel `{p}` and the sum of their pair rows
with the node weights.
-/

@[expose] public section

set_option Elab.async false

namespace {NS}

open CAS.Numerics Finset{KOPEN}

/-- At all `32` nodes of panel `{p}`, the output of `{OUTF}` has `1` in its
`128`-bit flag slot `{NP2}`, certifying the packed row guards and the caps on sums of
absolute values. -/
{stmt(f"{NAME}FlagsP{p}", f"∀ i < 32, slot 128 ({FLAGN}) ({OUTF} {p} i) = 1")}
  intro i hi
  interval_cases i
  exacts [{flags}]
{absthm}
/-- The pair rows of the `32` nodes of panel `{p}` with the node weights, plus the bias. -/
def {NAME}PanelLitP{p} : ℕ :=
  computed_nat% (Int.toNat (
      {terms}
      zBias 256 {NP2}))

/-- The panel `{p}` literal for `{OUTF}`, cast to `ℤ`, equals the sum of its
`32` pair rows with integer weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 {NP2}`.
`{WIDE}` widens the `{NP2}` signed pair slots from `128` to `256` bits before weighting. -/
{stmt(f"{NAME}PanelP{p}", f"({NAME}PanelLitP{p} : ℤ) = {PSUM} {p} + zBias 256 {NP2}")}
  unfold {NAME}PanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [{rws}]
  decide +kernel

end {NS}
"""
    write(os.path.join(DEV, f'Panel{p}.lean'), src)

if len(args) == 1:
    imps = "".join(f"public import {OUT_MOD}.{DIR}.Panel{p}\n" for p in range(40)) + \
        "".join(f"public meta import {OUT_MOD}.{DIR}.Panel{p}\n" for p in range(40))
    lit = "\n      ".join(f"(({NAME}PanelLitP{p} : ℤ) - zBias 256 {NP2}) +" for p in range(40))
    hs = "".join(f"  have h{p} := {NAME}PanelP{p}\n" for p in range(40))
    hsum = " +\n    ".join(" + ".join(f"h{p}" for p in range(r, min(r + 10, 40))) for r in range(0, 40, 10))
    flags = ",\n      ".join(", ".join(f"{NAME}FlagsP{p}" for p in range(r, min(r + 5, 40)))
                              for r in range(0, 40, 5))
    absthm = ""
    if sec == 'even':
        absk = ",\n      ".join(", ".join(f"evenTabAbsP{p}" for p in range(r, min(r + 5, 40)))
                                 for r in range(0, 40, 5))
        absthm = f"""
/-- At all `40 * 32` quadrature nodes, each component of all `19` intermediate tables has
coefficient sum at most `2^51`, as checked by `evenTabAbsOk`. -/
theorem evenTabAbs : ∀ p < 40, ∀ i < 32, evenTabAbsOk p i = true := by
  intro p hp
  interval_cases p
  exacts [{absk}]
"""
    absdoc = " and the coefficient bounds of the tables" if sec == 'even' else ""
    sep = " " if len(f"    ({NAME}TotalLit : ℤ) = ∑ p ∈ range 40, {PSUM} p + zBias 256 {NP2} := by") <= 100 \
        else "\n      "
    src = HDR + imps + f"""
/-!
# {KTITLE} over the rule

The flags{absdoc} at all `1280` nodes of the rule with `40`
panels, and the sum `{NAME}TotalLit` of the pair rows of all nodes with the node weights
(`{NAME}Total`).
-/

@[expose] public section

set_option Elab.async false

namespace {NS}

open CAS.Numerics Finset{KOPEN}

/-- For all `p < 40` and `i < 32`, the output of `{OUTF}` has `1` in its
`128`-bit flag slot `{NP2}`, certifying the packed row guards and the caps on sums of
absolute values. -/
{stmt(f"{NAME}Flags", f"∀ p < 40, ∀ i < 32, slot 128 ({FLAGN}) ({OUTF} p i) = 1")}
  intro p hp
  interval_cases p
  exacts [{flags}]
{absthm}
/-- The pair rows of all nodes with the node weights, plus the bias. -/
def {NAME}TotalLit : ℕ :=
  computed_nat% (Int.toNat (
      {lit}
      zBias 256 {NP2}))

/-- The stored total for `{OUTF}`, cast to `ℤ`, equals the sum of its `40`
weighted panel pair rows plus `zBias 256 {NP2}`. Pair slots have width `256`; node weights
use scale `2^64`. -/
theorem {NAME}Total :
    ({NAME}TotalLit : ℤ) ={sep}∑ p ∈ range 40, {PSUM} p + zBias 256 {NP2} := by
  have hlit : ({NAME}TotalLit : ℤ) =
      {lit}
      zBias 256 {NP2} := by decide +kernel
{hs}  simp only [sum_range_succ, sum_range_zero, zero_add]
  linear_combination hlit + {hsum}

end {NS}
"""
    write(f'{OUT_ROOT}/{TOTAL}.lean', src)
print('ok')
