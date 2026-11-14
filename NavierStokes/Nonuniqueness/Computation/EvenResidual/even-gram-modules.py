#!/usr/bin/env python3
"""Write the block certificates of the even node sums (EvenResidual/Certificates/EvGramBlock*.lean)
and the stored module EvenResidual/GramBlocksStored.lean.

The 1807 nodes form 37 blocks of 50 nodes from 50 k (7 nodes in the last block). Every
certificate defines the block literal by `nat_literal% (evGramBlockPack k0 n)` and checks it in
the kernel with `evGramBlockSpec_of_check (by decide +kernel)`.

Usage: even-gram-modules.py ROOT   (ROOT the directory containing PDE/)
"""
import os
import sys
import textwrap

HDR = """/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/
module
"""

NS = "NavierStokes.Nonuniqueness.EvenResidual"
BASE = "NavierStokes.Nonuniqueness.EvenResidual"


def theorem_doc(text):
    """Wrap a declaration docstring without splitting inline code."""
    parts = text.split('`')
    for i in range(1, len(parts), 2):
        parts[i] = parts[i].replace(' ', '\u00a0')
    text = '`'.join(parts)
    return textwrap.fill(f'/-- {text} -/', 100, break_long_words=False,
                         break_on_hyphens=False).replace('\u00a0', ' ') + '\n'


def block(k):
    k0 = 50 * k
    n = 50 if k < 36 else 7
    last = k0 + n - 1
    doc = theorem_doc(
        f'The 384-bit signed slot `19 * s + a` of `evGramBlockLit{k}` stores the sum of '
        f'`evNodeTerm s i a` over nodes `{k0} ≤ i < {k0 + n}`, for `s < 8` and `a < 19`.')
    return HDR + f"""
public import {BASE}.GramBlocks
public import CAS.Numerics.NatLiteral
meta import {BASE}.GramBlocks

/-!
# The even node sums of the nodes {k0} to {last}

The node sums of the nodes `{k0}` to `{last}` (`evGramBlockLit{k}`), computed during elaboration
by `evGramBlockPack`; the kernel compares every slot with its node sum (`evGramBlock{k}_spec`).
Written by `Computation/EvenResidual/even-gram-modules.py`.
-/

@[expose] public section

namespace {NS}

/-- The node sums of the nodes `{k0}` to `{last}`. -/
def evGramBlockLit{k} : ℕ := nat_literal% (evGramBlockPack {k0} {n})

{doc}theorem evGramBlock{k}_spec : EvGramBlockSpec evGramBlockLit{k} {k0} {n} :=
  evGramBlockSpec_of_check (by decide +kernel)

end {NS}
"""


def stored():
    imports = "\n".join(f"public import {BASE}.Certificates.EvGramBlock{k}" for k in range(37))
    cases = "\n".join(f"  | {k} => evGramBlockLit{k}" for k in range(36)) + "\n  | _ => evGramBlockLit36"
    specs = "\n".join(f"  · exact evGramBlock{k}_spec" for k in range(37))
    doc = theorem_doc(
        'For each `k < 37`, the 152 signed 384-bit slots of `evGramBlockLitN k` store the sums of '
        'the eight integer terms for the 19 even fields over the block starting at `50 * k`: '
        '50 nodes for `k < 36`, seven for `k = 36`.')
    return HDR + f"""
{imports}
import Mathlib.Tactic.IntervalCases

/-!
# The stored node sums of the even kernel

The block literals `evGramBlockLitN k` of the 37 blocks of `50` nodes from `50 k` (`7` nodes in
the last block) store the node sums of their blocks (`evGramBlocksSpec`). Written by
`Computation/EvenResidual/even-gram-modules.py`.
-/

@[expose] public section

namespace {NS}

/-- The block literal of the block `k`. -/
def evGramBlockLitN (k : ℕ) : ℕ :=
  match k with
{cases}

{doc}theorem evGramBlocksSpec : EvGramBlocksSpec evGramBlockLitN := by
  intro k hk
  interval_cases k
{specs}

end {NS}
"""


def main():
    root = sys.argv[1]
    d = os.path.join(root, "NavierStokes/Nonuniqueness/EvenResidual")
    os.makedirs(os.path.join(d, "Certificates"), exist_ok=True)
    for k in range(37):
        with open(os.path.join(d, "Certificates", f"EvGramBlock{k}.lean"), "w") as f:
            f.write(block(k))
    with open(os.path.join(d, "GramBlocksStored.lean"), "w") as f:
        f.write(stored())


if __name__ == "__main__":
    main()
