"""Write the Lean modules that store the shared tables of the compensation pairing on the ball
(Ball/QTables/).

RhoRows: for each of the 24 panels of the radial rule one shard stores, for 16 nodes (half a panel) and both
mode types (cos((2m+1) t), sin((2m+2) t), t = pi x / 64), the 300 weighted radial modes
`rhoWeighted t m p i` as biased 82-bit slots (row 2 j + t), precomputed (`precomputed%`; the
shards are written through `mark` of scripts/precomputed.py, which gives them the size and hash
of their data files, `0 0x0` before `scripts/precomputed.py write` has written them) and
certified by `cega [fast]`. The collector joins the panels.

Usage: generate-q-tables.py REPOSITORY_ROOT
"""
import importlib.util, os, sys
from pathlib import Path
_spec = importlib.util.spec_from_file_location(
    'precomputed', Path(__file__).resolve().parents[4] / 'scripts' / 'precomputed.py')
precomputed = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(precomputed)

HEADER = """/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module
"""
PANELS = 24


import textwrap


def _doc(text):
    parts = text.split('`')
    for i in range(1, len(parts), 2):
        parts[i] = parts[i].replace(' ', '\u00a0')
    return textwrap.fill('/-- ' + '`'.join(parts) + '\u00a0-/', 100,
                         break_long_words=False, break_on_hyphens=False).replace('\u00a0', ' ') + '\n'


def rho_shard(p, h):
    name = f"rhoRowsP{p}H{h}"
    return HEADER + f"""
public import NavierStokes.Nonuniqueness.Ball.QTables.NodeWeights
public import CAS.Numerics.ComputedLiteral
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.Ball.QTables.NodeWeights

/-!
# Weighted radial modes of the compensation entries at nodes `{16 * h}` to `{16 * h + 15}` of panel `{p}`
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The weighted radial modes of both types at nodes `{16 * h} + j`, `j < 16`, of panel `{p}`
(row `2 j + t`, slot `m`), precomputed (`precomputed%`). -/
def {name} : ℕ :=
  computed_nat% (packSlots (82 * 300) 32 fun r ↦
    packSlots 82 300 fun m ↦ encodeSlot 82 (rhoWeighted (r % 2) m {p} ({16 * h} + r / 2)))

/-- The stored rows are the weighted radial modes. -/
theorem {name}_spec : ∀ r : Fin 32,
    slot (82 * 300) r {name} =
      packSlots 82 300 fun m ↦ encodeSlot 82 (rhoWeighted (r % 2) m {p} ({16 * h} + r / 2)) := by
  cega [fast, batch := 4]

end NavierStokes.Nonuniqueness.Ball
"""


def rho_collector():
    imports = "".join(
        f"public import NavierStokes.Nonuniqueness.Ball.QTables.RhoRows.P{p}H{h}\n"
        for p in range(PANELS) for h in range(2))
    chain = "".join(f"  if p = {p} then (if i < 16 then rhoRowsP{p}H0 else rhoRowsP{p}H1) else\n"
                    for p in range(PANELS - 1))
    chain += f"  if i < 16 then rhoRowsP{PANELS - 1}H0 else rhoRowsP{PANELS - 1}H1"
    def bullets(h):
        out = []
        for p in range(PANELS):
            red = "" if p == 0 else "Nat.reduceEqDiff, "
            out.append(f"    · simp only [↓reduceIte, {red}{'hi' if h == 0 else 'hi2'}]\n"
                       f"      exact (rhoRowsP{p}H{h}_spec ⟨2 * (i - {16 * h}) + t, by omega⟩).trans (by\n"
                       f"        rw [show (2 * (i - {16 * h}) + t) % 2 = t by omega,\n"
                       f"          show {16 * h} + (2 * (i - {16 * h}) + t) / 2 = i by omega])")
        return "\n".join(out)
    alts0 = bullets(0)
    alts1 = bullets(1)
    return HEADER + imports + f"""
/-!
# The stored weighted radial modes of the compensation entries

`rhoRow t p i` reads the row of the `300` weighted radial modes of type `t` at node `i` of
panel `p` from the shard literals; `rhoRow_eq` identifies it with the packed `rhoWeighted`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The shard literal holding node `i` of panel `p`. -/
def rhoRowsShard (p i : ℕ) : ℕ :=
{chain}

/-- The stored row of type `t` at node `i` of panel `p`. -/
def rhoRow (t p i : ℕ) : ℕ := slot (82 * 300) (2 * (i % 16) + t) (rhoRowsShard p i)

{_doc('At all 32 nodes of each of the 24 panels, the stored row encodes the 300 weighted radial-mode integers in signed 82-bit slots.')}theorem rhoRow_eq {{t p i : ℕ}} (ht : t < 2) (hp : p < {PANELS}) (hi : i < 32) :
    rhoRow t p i = packSlots 82 300 fun m ↦ encodeSlot 82 (rhoWeighted t m p i) := by
  unfold rhoRow rhoRowsShard
  rcases (show i < 16 ∨ 16 ≤ i by omega) with hi' | hi'
  · have hi : i < 16 := hi'
    rw [show i % 16 = i - 0 by omega]
    interval_cases p
{alts0}
  · have hi2 : ¬ i < 16 := by omega
    rw [show i % 16 = i - 16 by omega]
    interval_cases p
{alts1}

end NavierStokes.Nonuniqueness.Ball
"""


def g_shard(s, h):
    name = f"gNodeRowsS{s}H{h}"
    lo = 256 * h
    return HEADER + f"""
public import NavierStokes.Nonuniqueness.Ball.QTables.GRowDefs
public import CAS.Numerics.ComputedLiteral
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.Ball.QTables.GRowDefs

/-!
# Radial combinations of entry `{s}` at panels `{8 * h}` to `{8 * h + 7}`
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The rows `gNodeRow {s} p i` at the `256` nodes of panels `{8 * h}` to `{8 * h + 7}`
(row `32 (p - {8 * h}) + i`), computed during elaboration. -/
def {name} : ℕ :=
  computed_nat% (packSlots (136 * 150) 256 fun r ↦
    gNodeRowWith (qRowsWide {s}) {s} ({8 * h} + r / 32) (r % 32))

/-- The stored rows are the radial combinations. -/
theorem {name}_spec : ∀ r : Fin 256,
    slot (136 * 150) r {name} = gNodeRowWith (qRowsWide {s}) {s} ({8 * h} + r / 32) (r % 32) := by
  cega [fast, batch := 256]

/-- Every slot of every stored row lies below `2 ^ 64`. -/
theorem {name}_high : ∀ r : Fin 256,
    Nat.land (slot (136 * 150) r {name}) gHighMask = 0 := by
  cega [fast, batch := 256]

end NavierStokes.Nonuniqueness.Ball
"""


def g_collector():
    imports = "".join(
        f"public import NavierStokes.Nonuniqueness.Ball.QTables.GRows.S{s}H{h}\n"
        for s in range(6) for h in range(3))
    chain = ""
    for s in range(6):
        inner = (f"(if h = 0 then gNodeRowsS{s}H0 else if h = 1 then gNodeRowsS{s}H1\n"
                 f"    else gNodeRowsS{s}H2)")
        chain += (f"  if s.val = {s} then {inner} else\n" if s < 5 else f"  {inner}")
    def case(s, h, which):
        red = "↓reduceIte, Nat.reduceEqDiff" if s > 0 else "↓reduceIte"
        hred = "" if (h == 0 or s > 0) else ", Nat.reduceEqDiff"
        if which == "eq":
            return (f"    · simp only [{red}{hred}, hh]\n"
                    f"      rw [gNodeRowsS{s}H{h}_spec ⟨32 * (p % 8) + i, by omega⟩, ← gNodeRowWith_eq]\n"
                    f"      congr 1 <;> first | omega | (dsimp only; omega)")
        return (f"    · simp only [{red}{hred}, hh]\n"
                f"      exact gNodeRowsS{s}H{h}_high ⟨32 * (p % 8) + i, by omega⟩")
    def body(which):
        out = []
        for h in range(3):
            out.append(f"  · have hh : p / 8 = {h} := by omega")
            out.append("    fin_cases s")
            for s in range(6):
                out.append(case(s, h, which))
        return "\n".join(out)
    return HEADER + imports + f"""
/-!
# The stored radial combinations of the compensation entries

`gNodeRowStored s p i` reads the row of the `150` radial combinations of entry `s` at node `i` of
panel `p` from the shard literals; it equals `gNodeRow s p i` (`gNodeRowStored_eq`) and every
slot lies below `2 ^ 64` (`gNodeRowStored_high`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The shard literal of entry `s` holding panels `8 h` to `8 h + 7`. -/
def gNodeShard (s : Fin 6) (h : ℕ) : ℕ :=
{chain}

/-- The stored row of entry `s` at node `i` of panel `p`. -/
def gNodeRowStored (s : Fin 6) (p i : ℕ) : ℕ :=
  slot (136 * 150) (32 * (p % 8) + i) (gNodeShard s (p / 8))

{_doc('For each of the six entries at all 768 radial nodes, the stored row equals the rounded compensation-combination program.')}theorem gNodeRowStored_eq (s : Fin 6) {{p i : ℕ}} (hp : p < 24) (hi : i < 32) :
    gNodeRowStored s p i = gNodeRow s p i := by
  unfold gNodeRowStored gNodeShard
  rcases (show p / 8 = 0 ∨ p / 8 = 1 ∨ p / 8 = 2 by omega) with h0 | h0 | h0
{body("eq")}

{_doc('Every stored compensation-combination row has zero bits in the guarded high part of its 150 slots.')}theorem gNodeRowStored_high (s : Fin 6) {{p i : ℕ}} (hp : p < 24) (hi : i < 32) :
    Nat.land (gNodeRowStored s p i) gHighMask = 0 := by
  unfold gNodeRowStored gNodeShard
  rcases (show p / 8 = 0 ∨ p / 8 = 1 ∨ p / 8 = 2 by omega) with h0 | h0 | h0
{body("high")}

end NavierStokes.Nonuniqueness.Ball
"""


def main():
    root = sys.argv[1]
    d = os.path.join(root, "NavierStokes/Nonuniqueness/Ball/QTables/RhoRows")
    os.makedirs(d, exist_ok=True)
    for p in range(PANELS):
        for h in range(2):
            with open(os.path.join(d, f"P{p}H{h}.lean"), "w") as f:
                module = f"NavierStokes.Nonuniqueness.Ball.QTables.RhoRows.P{p}H{h}"
                f.write(precomputed.mark(rho_shard(p, h), module))
    with open(os.path.join(root, "NavierStokes/Nonuniqueness/Ball/QTables/RhoRows.lean"),
              "w") as f:
        f.write(rho_collector())
    d = os.path.join(root, "NavierStokes/Nonuniqueness/Ball/QTables/GRows")
    os.makedirs(d, exist_ok=True)
    for s in range(6):
        for h in range(3):
            with open(os.path.join(d, f"S{s}H{h}.lean"), "w") as f:
                f.write(g_shard(s, h))
    with open(os.path.join(root, "NavierStokes/Nonuniqueness/Ball/QTables/GRows.lean"),
              "w") as f:
        f.write(g_collector())


if __name__ == "__main__":
    main()
