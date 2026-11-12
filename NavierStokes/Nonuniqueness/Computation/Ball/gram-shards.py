#!/usr/bin/env python3
"""Generate the shard modules of the Gram kernel: QGram/Shards/P{p}G{g}.lean (the outputs of the
kernel at nodes 8g, ..., 8g + 7 of panel p, both sectors, with their kernel checks and flags, and
the weighted pair sums of the blocks of four nodes 2g and 2g + 1) and QGram/Shards/Panel{p}.lean
(the panel sums and flags). Every module is checked with `Elab.async false`, so that its nodes are
checked one after the other and its memory is that of one node. The literals are
precomputed (`precomputed%`): every module is written through `mark` of scripts/precomputed.py,
which gives them the size and hash of their data files (`0 0x0` before
`scripts/precomputed.py write` has written them).

Usage (from the repository root; optional panel numbers, all 40 by default):
  python3 NavierStokes/Nonuniqueness/Computation/Ball/gram-shards.py [p ...]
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
DEV = 'NavierStokes/Nonuniqueness/Ball/QGram/Shards'
B = 'NavierStokes.Nonuniqueness.Ball.QGram'
HDR = """/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

"""
SEC = {'odd': dict(n=25, N=1260), 'even': dict(n=19, N=1257)}
os.makedirs(DEV, exist_ok=True)
panels = [int(x) for x in sys.argv[1:]] if len(sys.argv) > 1 else range(40)

def out_expr(sec, p, i):
    N = SEC[sec]['N']
    return (f"gramNodeOut {sec}GramData\n"
            f"    (gramQRows qMatLit (gramNodeU {p} {i}) (gramNodeV 40 {i})) gramMomentZ\n"
            f"    (slot (80 * {N}) {2*i} {sec}GramNodesP{p}) (slot (80 * {N}) {2*i+1} {sec}GramNodesP{p})\n"
            f"    (2 ^ 57) (12 * 2 ^ 52)")

for p in panels:
    for g in range(4):
        L = [HDR + f"public import {B}.GramNodes\n"
             f"public import {B}.Nodes.OddP{p}\npublic import {B}.Nodes.EvenP{p}\n"
             "public import CAS.Numerics.ComputedLiteral\n"
             f"public meta import {B}.GramNodes\n"
             f"public meta import {B}.Nodes.OddP{p}\npublic meta import {B}.Nodes.EvenP{p}\n",
             f"""
/-!
# The Gram kernel at nodes `{8*g}`, …, `{8*g+7}` of panel `{p}`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `{2*g}` and `{2*g+1}`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
"""]
        for q in (2 * g, 2 * g + 1):
            nodes = range(4 * q, 4 * q + 4)
            for i in nodes:
                for sec in SEC:
                    L.append(f"""
/-- The output of the kernel at node `{i}` of panel `{p}`, {sec} sector. -/
def {sec}OutLitP{p}N{i} : ℕ :=
  computed_nat% ({out_expr(sec, p, i)})
""")
                L.append(f"""
/-- The odd and even Gram outputs at node `{i}` of panel `{p}` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU {p} {i} / gramNodeV 40 {i}`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP{p}N{i} : oddOut {p} {i} = oddOutLitP{p}N{i} ∧
    evenOut {p} {i} = evenOutLitP{p}N{i} := by
  have h0 := oddGramNodesP{p}_spec {2*i}
  have h1 := oddGramNodesP{p}_spec {2*i+1}
  have h2 := evenGramNodesP{p}_spec {2*i}
  have h3 := evenGramNodesP{p}_spec {2*i+1}
  rw [show (({2*i} : Fin 64) : ℕ) = {2*i} from rfl, show ({2*i} : ℕ) % 2 = 0 from rfl,
    show ({2*i} : ℕ) / 2 = {i} from rfl] at h0 h2
  rw [show (({2*i+1} : Fin 64) : ℕ) = {2*i+1} from rfl, show ({2*i+1} : ℕ) % 2 = 1 from rfl,
    show ({2*i+1} : ℕ) / 2 = {i} from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `{i}` of panel `{p}`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP{p}N{i} : slot 128 (25 * (25 + 1)) (oddOut {p} {i}) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut {p} {i}) = 1 := by
  rw [gramOutP{p}N{i}.1, gramOutP{p}N{i}.2]
  decide +kernel
""")
            for sec, d in SEC.items():
                np2 = d['n'] * (d['n'] + 1)
                terms = " +\n      ".join(f"(gramNodeWeight {p} {i} : ℤ) * pairsWide {np2} ({sec}Out {p} {i})" for i in nodes)
                lits = ") (Int.add (".join("")  # unused
                tl = [f"((gramNodeWeight {p} {i} : ℤ) * pairsWide {np2} {sec}OutLitP{p}N{i})" for i in nodes]
                sumexpr = "Int.add (Int.add (Int.add\n      " + tl[0] + "\n      " + tl[1] + ")\n      " + tl[2] + ")\n      " + tl[3]
                L.append(f"""
/-- The weighted pair rows of the nodes `{4*q}`, …, `{4*q+3}` of panel `{p}`, {sec} sector, plus the
bias. -/
def {sec}SumLitP{p}B{q} : ℕ :=
  computed_nat% (Int.toNat (Int.add ({sumexpr})
    (zBias 256 {np2})))

/-- On panel `{p}`, the stored {sec} sum over nodes `{4*q} ≤ i < {4*q+4}`, cast to `ℤ`, equals
the sum of their `pairsWide {np2}` rows with weights `gramNodeWeight` plus `zBias 256 {np2}`.
The weights use scale `2^64`; the `{np2}` signed pair slots are widened from `128` to `256` bits. -/
theorem {sec}SumP{p}B{q} : ({sec}SumLitP{p}B{q} : ℤ) =
    {terms} + zBias 256 {np2} := by
  rw [{", ".join(f"gramOutP{p}N{i}.{1 if sec == 'odd' else 2}" for i in nodes)}]
  decide +kernel
""")
        L.append("\nend NavierStokes.Nonuniqueness.Ball\n")
        write(os.path.join(DEV, f'P{p}G{g}.lean'), "".join(L))
print('ok')

# panel modules
for p in panels:
    L = [HDR + "".join(f"public import {B}.Shards.P{p}G{g}\n" for g in range(4)) +
         "".join(f"public meta import {B}.Shards.P{p}G{g}\n" for g in range(4)),
         f"""
/-!
# The Gram kernel on panel `{p}`

The flags of the `32` nodes of panel `{p}` and the sums of their weighted pair rows, both sectors,
from the four shards of the panel.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset
"""]
    for sec, d in SEC.items():
        np2 = d['n'] * (d['n'] + 1)
        flags = ",\n      ".join(", ".join(f"gramFlagsP{p}N{i}.{1 if sec == 'odd' else 2}" for i in range(r, r + 4)) for r in range(0, 32, 4))
        L.append(f"""
/-- At every node `i < 32` of panel `{p}` in the {sec} sector, the `128`-bit flag slot `{np2}`
is `1`, certifying the packed row guards and the caps on sums of absolute values. -/
theorem {sec}FlagsP{p} : ∀ i < 32, slot 128 ({d['n']} * ({d['n']} + 1)) ({sec}Out {p} i) = 1 := by
  intro i hi
  interval_cases i
  exacts [{flags}]
""")
        expr = "\n      ".join(f"(({sec}SumLitP{p}B{q} : ℤ) - zBias 256 {np2}) +" for q in range(8))
        L.append(f"""
/-- The weighted pair rows of the `32` nodes of panel `{p}`, {sec} sector, plus the bias. -/
def {sec}PanelLitP{p} : ℕ :=
  computed_nat% (Int.toNat (
      {expr}
      zBias 256 {np2}))

/-- The stored {sec} literal on panel `{p}`, cast to `ℤ`, equals the sum of all `32` node pair
rows with weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 {np2}`. Each row has `{np2}`
signed pair slots, widened from `128` to `256` bits by `pairsWide {np2}` before weighting. -/
theorem {sec}PanelP{p} : ({sec}PanelLitP{p} : ℤ) = {sec}PanelSum {p} + zBias 256 {np2} := by
  have hlit : ({sec}PanelLitP{p} : ℤ) =
      {expr}
      zBias 256 {np2} := by decide +kernel
""" + "".join(f"  have h{q} := {sec}SumP{p}B{q}\n" for q in range(8)) + f"""  unfold {sec}PanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  linear_combination hlit + {" + ".join(f"h{q}" for q in range(8))}
""")
    L.append("\nend NavierStokes.Nonuniqueness.Ball\n")
    write(os.path.join(DEV, f'Panel{p}.lean'), "".join(L))
print('panels ok')
