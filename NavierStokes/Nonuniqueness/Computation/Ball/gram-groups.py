#!/usr/bin/env python3
"""Generate the group row literals of the Gram kernel: QGram/GroupData/{Odd,Even}Cw0..4.lean
(the rows groupCwRow with kernel checks) and QGram/GramSectors.lean (the literal group lists, the
sector data and their equations), from the group lists of Ball/QMatrix/Groups.lean.

Usage (from the repository root):
  python3 NavierStokes/Nonuniqueness/Computation/Ball/gram-groups.py
"""
import os, re
DEV = 'NavierStokes/Nonuniqueness/Ball/QGram'
GROUPS = 'NavierStokes/Nonuniqueness/Ball/QMatrix/Groups.lean'
HDR = """/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

"""
src = open(GROUPS).read()
def groups(name):
    body = src[src.index(f"def {name} : List ModeGroup :="):]
    body = body[:body.index("]") + 1]
    return [(k, int(l), int(s), int(n)) for k, l, s, n in
            re.findall(r"⟨\.(\w+), (\d+), (\d+), (\d+)⟩", body)]
SECT = {'odd': dict(L=groups('oddGroupList'), F=25, nF=25, S=80, cw='oddCw', parts=5),
        'even': dict(L=groups('evenGroupList'), F=20, nF=19, S=64, cw='evenCw', parts=5)}
os.makedirs(os.path.join(DEV, 'GroupData'), exist_ok=True)
for sec, d in SECT.items():
    L = d['L']; F = d['F']; Sec = sec.capitalize()
    tot = sum(F * g[3] for g in L); per = tot / d['parts']
    parts = [[] for _ in range(d['parts'])]; acc = 0
    for j, g in enumerate(L):
        p = min(int(acc / per), d['parts'] - 1); parts[p].append((j, g)); acc += F * g[3]
    for p, items in enumerate(parts):
        out = [HDR + "public import NavierStokes.Nonuniqueness.Ball.QGram.SectorData\n"
               "public import CAS.Numerics.ComputedLiteral\n"
               "public meta import NavierStokes.Nonuniqueness.Ball.QGram.SectorData\n",
               f"""
/-!
# Group rows of the {sec} sector, part {p}

The group rows `groupCwRow {d['cw']} {F} {d['nF']} start size` of the {sec} mode groups
{items[0][0]} to {items[-1][0]} as biased natural literals computed during elaboration, each
checked by the kernel.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
"""]
        for j, (k, l, s, n) in items:
            row = f"groupCwRow {d['cw']} {F} {d['nF']} {s} {n}"
            out.append(f"""
/-- The group row of {sec} group `{j}` (modes `{s}`, …, `{s + n - 1}`) plus the bias. -/
def {sec}CwLit{j} : ℕ :=
  computed_nat% (Int.toNat (Int.add ({row}) (zBias 256 ({F} * {n}))))

/-- The stored {sec} group `{j}` (kind `{k}`, degree `{l}`, modes `{s} ≤ k < {s+n}`), cast to
`ℤ`, is its `groupCwRow` plus `zBias 256 ({F} * {n})`. The field stride is `{F}` for `{d['nF']}`
fields, with reversed mode order and `256`-bit coefficient slots at scale `2^160`. -/
theorem {sec}CwLit{j}_eq :
    ({sec}CwLit{j} : ℤ) = Int.add ({row}) (zBias 256 ({F} * {n})) := by
  decide +kernel
""")
        out.append("\nend NavierStokes.Nonuniqueness.Ball\n")
        open(os.path.join(DEV, f'GroupData/{Sec}Cw{p}.lean'), 'w').write("".join(out))
# the sector data
imp = "".join(f"public import NavierStokes.Nonuniqueness.Ball.QGram.GroupData.{s.capitalize()}Cw{p}\n"
              for s in SECT for p in range(SECT[s]['parts']))
out = [HDR + imp + "public import NavierStokes.Nonuniqueness.Ball.QGram.AngData\n"
       "public import NavierStokes.Nonuniqueness.Ball.QGram.FieldRowsData\n", """
/-!
# The sector data of the Gram kernel as literals

`oddGramData` and `evenGramData` hold the mode groups with their rows as literals (the group rows
of `GroupData`, the angular rows of `AngData`), so that the kernel reads them without computing;
the lists are `oddGramGroupData` and `evenGramGroupData` (`oddGramGroupLits_eq`,
`evenGramGroupLits_eq`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
"""]
for sec, d in SECT.items():
    L = d['L']; F = d['F']
    ents = []
    for j, (k, l, s, n) in enumerate(L):
        ents.append(f"(⟨.{k}, {l}, {s}, {n}⟩, Int.sub ({sec}CwLit{j} : ℤ) (zBias 256 ({F} * {n})),\n"
                    f"      Int.sub (angCosLit{l} : ℤ) (zBias 128 199),\n"
                    f"      Int.sub (angSinLit{l} : ℤ) (zBias 128 199))")
    out.append(f"""
/-- The {sec} mode groups with their rows as literals. -/
def {sec}GramGroupLits : List (ModeGroup × ℤ × ℤ × ℤ) :=
  [""" + ",\n    ".join(ents) + "]\n")
    out.append(f"""
/-- The {sec} sector of the Gram kernel. -/
def {sec}GramData : GramData where
  nFields := {d['nF']}
  F := {F}
  S := {d['S']}
  groups := {sec}GramGroupLits
""")
    # proof: the list of literal entries equals the mapped list
    hs = []
    for j, (k, l, s, n) in enumerate(L):
        hs.append(f"{sec}Entry_eq ({sec}CwLit{j}_eq) (angLit_eq ⟨{l}, by norm_num⟩ false)\n"
                  f"      (angLit_eq ⟨{l}, by norm_num⟩ true)")
    steps = []
    for j, (k, l, s_, n) in enumerate(L):
        steps.append(f"  refine congrArg₂ List.cons ({sec}Entry_eq {sec}CwLit{j}_eq\n"
                     f"    (angLit_eq {l} false) (angLit_eq {l} true)) ?_\n")
    pr = "by\n  unfold " + sec + "GramGroupLits " + sec + "GramGroupData " + sec + "GroupList\n" + "".join(steps) + "  rfl"
    out.append(f"""
/-- Removing the `256`-bit group bias and the two `128`-bit angular biases from the checked
literals recovers the {sec} coefficient row of stride `{F}` for `{d['nF']}` fields and the cosine
and sine angular rows of the same mode group `g`. -/
theorem {sec}Entry_eq {{g : ModeGroup}} {{c a0 a1 : ℕ}}
    (hc : (c : ℤ) =
      Int.add (groupCwRow {d['cw']} {F} {d['nF']} g.start g.size) (zBias 256 ({F} * g.size)))
    (h0 : (a0 : ℤ) = Int.add (angRowZ false g.degree) (zBias 128 199))
    (h1 : (a1 : ℤ) = Int.add (angRowZ true g.degree) (zBias 128 199)) :
    (g, Int.sub (c : ℤ) (zBias 256 ({F} * g.size)), Int.sub (a0 : ℤ) (zBias 128 199),
        Int.sub (a1 : ℤ) (zBias 128 199)) =
      (g, groupCwRow {d['cw']} {F} {d['nF']} g.start g.size, angRowZ false g.degree,
        angRowZ true g.degree) := by
  rw [hc, h0, h1]
  simp only [Int.add_def, Int.Internal.Linear.sub_fold, add_sub_cancel_right]

/-- The literal list of all `{len(L)}`{sec} mode groups equals `{sec}GramGroupData`:
each entry has its coefficient row and both angular rows with the storage biases removed. -/
theorem {sec}GramGroupLits_eq : {sec}GramGroupLits = {sec}GramGroupData := {pr}
""")
out.append("\nend NavierStokes.Nonuniqueness.Ball\n")
open(os.path.join(DEV, 'GramSectors.lean'), 'w').write("".join(out))
print('ok', {s: [len(SECT[s]['L'])] for s in SECT})
