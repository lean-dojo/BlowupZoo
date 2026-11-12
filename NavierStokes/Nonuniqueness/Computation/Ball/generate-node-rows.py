"""Write the Lean modules that store the radial factors of all basis functions at the nodes of
the radial rule (Ball/NodeRows/).

For each sector the 768 nodes (24 panels of 32) and the two components give 1536 rounded rows
`evenRadialNodeValue c p i` (signed 80-bit slots of 2^48 times the reduced factors, one slot per
mode). A shard module stores the rows of 32 nodes (one panel), computed during elaboration
(`computed_nat%`), and proves by `cega [fast]` that every stored row is the rounded row; the
kernel profile re-checks them in the kernel. The collector module of a sector joins the shards.

Usage: generate-node-rows.py REPOSITORY_ROOT
"""
import os, sys

HEADER = """/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module
"""
PANELS = 24
SECTORS = {'even': (1257, 'Even'), 'odd': (1260, 'Odd')}


import textwrap


def _doc(text):
    parts = text.split('`')
    for i in range(1, len(parts), 2):
        parts[i] = parts[i].replace(' ', '\u00a0')
    return textwrap.fill('/-- ' + '`'.join(parts) + '\u00a0-/', 100,
                         break_long_words=False, break_on_hyphens=False).replace('\u00a0', ' ') + '\n'


def shard_module(sector, p):
    n, cap = SECTORS[sector]
    name = f"{sector}NodeRowsP{p}"
    return HEADER + f"""
public import NavierStokes.Nonuniqueness.Ball.RadialNodeValues
public import CAS.Numerics.ComputedLiteral
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.Ball.RadialNodeValues

/-!
# Radial factors of the {sector} modes at the nodes of panel `{p}`
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The widened rounded rows of components `0` and `1` of the {sector} modes at the `32` nodes of
panel `{p}` (row `2 i + c`), computed during elaboration. -/
def {name} : ℕ :=
  computed_nat% (packSlots (210 * {n}) 64 fun r ↦
    nodeRowCert ({sector}RadialNodeValue (r % 2) {p} (r / 2) % 2 ^ (80 * {n})) {n})

/-- The stored rows are the certified widened rows. -/
theorem {name}_spec : ∀ r : Fin 64,
    slot (210 * {n}) r {name} =
      nodeRowCert ({sector}RadialNodeValue (r % 2) {p} (r / 2) % 2 ^ (80 * {n})) {n} := by
  cega [fast, batch := 8]

/-- No stored row is zero, so every guard passed. -/
theorem {name}_pos : ∀ r : Fin 64, 0 < slot (210 * {n}) r {name} := by
  cega [fast, batch := 64]

end NavierStokes.Nonuniqueness.Ball
"""


def collector_module(sector):
    n, cap = SECTORS[sector]
    imports = "".join(
        f"public import NavierStokes.Nonuniqueness.Ball.NodeRows.{cap}P{p}\n"
        for p in range(PANELS))
    chain = "".join(f"  if p = {p} then {sector}NodeRowsP{p} else\n" for p in range(PANELS - 1))
    chain += f"  {sector}NodeRowsP{PANELS - 1}"
    def bullets(thm, extra):
        return "\n".join(
            f"  · simp only [↓reduceIte{'' if p == 0 else ', Nat.reduceEqDiff'}]\n"
            f"    exact {extra}({sector}NodeRowsP{p}_{thm} ⟨2 * i + c, by omega⟩)"
            + ("" if thm != "spec" else ".trans (by\n"
               "      rw [show (2 * i + c) % 2 = c by omega, show (2 * i + c) / 2 = i by omega])")
            for p in range(PANELS))
    return HEADER + imports + f"""
/-!
# The stored radial factors of the {sector} modes at the nodes

`{sector}NodeRow c p i` reads the widened row of component `c` at node `i` of panel `p` from the
shard literals; `{sector}NodeRow_eq` identifies it with `nodeRowCert` of `{sector}RadialNodeValue c p i`,
and `{sector}NodeRow_pos` shows that the guard of `nodeRowCert` passed.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The shard literal of panel `p`. -/
def {sector}NodeRowsPanel (p : ℕ) : ℕ :=
{chain}

/-- The stored widened row of component `c` at node `i` of panel `p`. -/
def {sector}NodeRow (c p i : ℕ) : ℕ := slot (210 * {n}) (2 * i + c) ({sector}NodeRowsPanel p)

{_doc(f'For both components at all 32 nodes of 24 panels, the stored {sector} row is the certified widening of its {n} signed 80-bit radial values to 210-bit slots with bias `2^61`, or zero if the guard fails.')}theorem {sector}NodeRow_eq {{c p i : ℕ}} (hc : c < 2) (hp : p < {PANELS}) (hi : i < 32) :
    {sector}NodeRow c p i =
      nodeRowCert ({sector}RadialNodeValue c p i % 2 ^ (80 * {n})) {n} := by
  unfold {sector}NodeRow {sector}NodeRowsPanel
  interval_cases p
{bullets("spec", "")}

{_doc(f'Every stored {sector} node row is nonzero, so its certified-widening guard passed.')}theorem {sector}NodeRow_pos {{c p i : ℕ}} (hc : c < 2) (hp : p < {PANELS}) (hi : i < 32) :
    0 < {sector}NodeRow c p i := by
  unfold {sector}NodeRow {sector}NodeRowsPanel
  interval_cases p
{bullets("pos", "")}

end NavierStokes.Nonuniqueness.Ball
"""


def main():
    root = sys.argv[1]
    d = os.path.join(root, "NavierStokes/Nonuniqueness/Ball/NodeRows")
    os.makedirs(d, exist_ok=True)
    for sector, (n, cap) in SECTORS.items():
        for p in range(PANELS):
            with open(os.path.join(d, f"{cap}P{p}.lean"), "w") as f:
                f.write(shard_module(sector, p))
        with open(os.path.join(d, f"{cap}.lean"), "w") as f:
            f.write(collector_module(sector))


if __name__ == "__main__":
    main()
