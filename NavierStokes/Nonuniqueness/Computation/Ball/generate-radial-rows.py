"""Write the Lean modules that store and certify the packed coefficient rows of the radial
evaluation (Ball/RadialRows/).

For each sector (even: powers 2j + 1, odd: powers 2j) and component c in {0, 1}, the 158 rows
j = 0, ..., 157 are split into shards of 10 rows. A shard module computes its rows during
elaboration (`computed_nat%`, one literal of up to 10 packed rows) and proves by `cega [fast]` that
every stored row is `radialCoeffRow` of the mode table at its power; the kernel profile re-checks
the rows in the kernel. The collector module of a sector joins the shards.

Usage: generate-radial-rows.py REPOSITORY_ROOT
"""
import os, sys

HEADER = """/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module
"""
ROWS = 158
SHARD = 10
SECTORS = {'even': (1257, 1, 'Even'), 'odd': (1260, 0, 'Odd')}

import textwrap


def _doc(text):
    parts = text.split('`')
    for i in range(1, len(parts), 2):
        parts[i] = parts[i].replace(' ', '\u00a0')
    return textwrap.fill('/-- ' + '`'.join(parts) + '\u00a0-/', 100,
                         break_long_words=False, break_on_hyphens=False).replace('\u00a0', ' ') + '\n'


def shard_module(sector, c, s):
    n, eps, cap = SECTORS[sector]
    lo = s * SHARD
    size = min(SHARD, ROWS - lo)
    name = f"{sector}RadialRowsC{c}S{s}"
    power = f"2 * ({lo} + i) + {eps}" if eps else f"2 * ({lo} + i)"
    return HEADER + f"""
public import NavierStokes.Nonuniqueness.Ball.RadialModeChecks
public import CAS.Numerics.ComputedLiteral
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.Ball.RadialModeChecks

/-!
# Radial coefficient rows `{lo}, …, {lo + size - 1}` of component `{c}` of the {sector} modes
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The packed coefficient rows `j = {lo}, …, {lo + size - 1}` (power `2j{' + 1' if eps else ''}`) of
component `{c}` of the {sector} modes, computed during elaboration. -/
def {name} : ℕ :=
  computed_nat% (packSlots (radialSlotWidth * {n}) {size} fun i ↦
    radialCoeffRow radialRootExponent radialCoeffBits radialSlotWidth {n} {sector}RadialMode {c}
      ({power}))

/-- The stored rows are the coefficient rows. -/
theorem {name}_spec : ∀ i : Fin {size},
    slot (radialSlotWidth * {n}) i {name} =
      radialCoeffRow radialRootExponent radialCoeffBits radialSlotWidth {n} {sector}RadialMode {c}
        ({power}) := by
  cega [fast, batch := {size}]

end NavierStokes.Nonuniqueness.Ball
"""

def collector(sector):
    n, eps, cap = SECTORS[sector]
    shards = (ROWS + SHARD - 1) // SHARD
    imports = "".join(f"public import NavierStokes.Nonuniqueness.Ball.RadialRows.{cap}C{c}S{s}\n"
                      for c in (0, 1) for s in range(shards))
    def lookup(c):
        lines = []
        for s in range(shards):
            lo = s * SHARD
            body = f"slot (radialSlotWidth * {n}) (j - {lo}) {sector}RadialRowsC{c}S{s}"
            if s < shards - 1:
                lines.append(f"  if j < {lo + SHARD} then {body} else")
            else:
                lines.append(f"  {body}")
        return "\n".join(lines)
    def proof(c):
        out = []
        for s in range(shards):
            lo = s * SHARD
            size = min(SHARD, ROWS - lo)
            out.append(f"  · have h := {sector}RadialRowsC{c}S{s}_spec ⟨j - {lo}, by omega⟩")
        return out
    par = "1" if eps else "0"
    other = "j * 2 + 1" if not eps else "j * 2"
    text = HEADER + f"""
{imports}
/-!
# The stored radial coefficient rows of the {sector} modes

`{sector}RadialRow c j` reads row `j` (the power `2j{' + 1' if eps else ''}`) of component `c` from the shard
literals; `{sector}RadialRow_eq` identifies it with `radialCoeffRow`. The powers of the other parity
have the bias row (`radialCoeffRow_eq_biasRow`), since every {sector} mode has parity `{par}`. Hence
`{sector}RadialNodeRowStored`, the packed evaluation from the stored rows, equals `radialNodeRow`
(`{sector}RadialNodeRowStored_eq`), and the bounds of `abs_{sector}RadialNodeRow_sub_le` hold for it.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- Row `j` of component `0` of the {sector} radial coefficients, from the shard literals. -/
def {sector}RadialRow0 (j : ℕ) : ℕ :=
{lookup(0)}

/-- Row `j` of component `1` of the {sector} radial coefficients, from the shard literals. -/
def {sector}RadialRow1 (j : ℕ) : ℕ :=
{lookup(1)}

/-- Row `j` of component `c` of the {sector} radial coefficients. -/
def {sector}RadialRow (c j : ℕ) : ℕ := if c = 0 then {sector}RadialRow0 j else {sector}RadialRow1 j
"""
    # equality proofs
    for c in (0, 1):
        text += f"""
private theorem {sector}RadialRow{c}_eq {{j : ℕ}} (hj : j < {ROWS}) :
    {sector}RadialRow{c} j = radialCoeffRow radialRootExponent radialCoeffBits radialSlotWidth {n}
      {sector}RadialMode {c} (2 * j{' + 1' if eps else ''}) := by
  unfold {sector}RadialRow{c}
"""
        for s in range(shards):
            lo = s * SHARD
            size = min(SHARD, ROWS - lo)
            spec = f"{sector}RadialRowsC{c}S{s}_spec ⟨j - {lo}, by omega⟩"
            if s < shards - 1:
                text += f"""  by_cases h{s} : j < {lo + SHARD}
  · simp only [h{s}, ↓reduceIte]
    have h := {spec}
    simp only at h
    rw [h, show {lo} + (j - {lo}) = j by omega]
  simp only [h{s}, ↓reduceIte]
"""
            else:
                text += f"""  have h := {spec}
  simp only at h
  rw [h, show {lo} + (j - {lo}) = j by omega]
"""
    text += f"""
{_doc(f'The {ROWS} stored rows of each component equal the {n}-mode coefficient program at powers `2j{" + 1" if eps else ""}`.')}theorem {sector}RadialRow_eq {{c j : ℕ}} (hc : c ≤ 1) (hj : j < {ROWS}) :
    {sector}RadialRow c j = radialCoeffRow radialRootExponent radialCoeffBits radialSlotWidth {n}
      {sector}RadialMode c (2 * j{' + 1' if eps else ''}) := by
  unfold {sector}RadialRow
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with rfl | rfl
  · simp only [↓reduceIte]; exact {sector}RadialRow0_eq hj
  · simp only [one_ne_zero, ↓reduceIte]; exact {sector}RadialRow1_eq hj

/-- The rows of all powers from the stored literals: the bias row at powers of parity
`{1 - eps}`. -/
def {sector}RadialRowAt (c p : ℕ) : ℕ :=
  if p % 2 = {eps} then {sector}RadialRow c (p / 2) else biasRow radialSlotWidth {n}

{_doc(f'The stored {sector} row selector agrees with the coefficient program at every active power, using a bias row for the opposite parity.')}theorem {sector}RadialRowAt_eq {{c p : ℕ}} (hc : c ≤ 1) (hp : p < radialPowerCount) :
    {sector}RadialRowAt c p = radialCoeffRow radialRootExponent radialCoeffBits radialSlotWidth {n}
      {sector}RadialMode c p := by
  unfold {sector}RadialRowAt
  split_ifs with h
  · rw [{sector}RadialRow_eq hc (by unfold radialPowerCount at hp; omega)]
    congr 1
    omega
  · refine (radialCoeffRow_eq_biasRow (fun k hk ↦ ?_) (fun k hk ↦ ?_)).symm
    · exact one_le_degree_of_radialModeCheck ({sector}RadialMode_check ⟨k, hk⟩)
    · have hpar : ({sector}RadialMode k).parity = {eps} := {sector}RadialMode_parity ⟨k, hk⟩
      rw [hpar]
      omega

/-- The packed radial values of the {sector} modes at `s = u / v` from the stored rows. -/
def {sector}RadialNodeRowStored (c u v : ℕ) : ℕ :=
  packedPowerRow radialSlotWidth {n} radialPowerBits u v radialPowerCount ({sector}RadialRowAt c)

{_doc(f'Packed evaluation of the stored {sector} coefficient rows equals the {n}-mode radial node program at `u/v`.')}theorem {sector}RadialNodeRowStored_eq {{c : ℕ}} (hc : c ≤ 1) (u v : ℕ) :
    {sector}RadialNodeRowStored c u v = radialNodeRow radialRootExponent radialCoeffBits
      radialPowerBits radialSlotWidth radialPowerCount {n} {sector}RadialMode c u v :=
  packedPowerRow_eq_radialNodeRow (fun _ hp ↦ {sector}RadialRowAt_eq hc hp) u v

end NavierStokes.Nonuniqueness.Ball
"""
    return text

def main():
    root = sys.argv[1]
    d = os.path.join(root, 'NavierStokes/Nonuniqueness/Ball/RadialRows')
    os.makedirs(d, exist_ok=True)
    shards = (ROWS + SHARD - 1) // SHARD
    for sector, (n, eps, cap) in SECTORS.items():
        for c in (0, 1):
            for s in range(shards):
                with open(os.path.join(d, f"{cap}C{c}S{s}.lean"), 'w') as f:
                    f.write(shard_module(sector, c, s))
        with open(os.path.join(d, f"{cap}.lean"), 'w') as f:
            f.write(collector(sector))

if __name__ == '__main__':
    main()


# Refined root certificates (Ball/RefinedRoots/): shards of REFINE modes, each proving
# refinedRootCheck for its modes; the collector joins them.
REFINE = 160


def refine_shard(sector, s):
    n, eps, cap = SECTORS[sector]
    lo = s * REFINE
    size = min(REFINE, n - lo)
    name = f"{sector}RefinedRootCheckS{s}"
    return HEADER + f"""
public import NavierStokes.Nonuniqueness.Ball.RefinedRoots
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.Ball.RefinedRoots

/-!
# Refined roots of the {sector} modes `{lo}` to `{lo + size - 1}`
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

/-- The refinement checks of the {sector} modes `{lo} + i`, `i < {size}`. -/
theorem {name} : ∀ i : Fin {size},
    refinedRootCheck ({sector}RadialMode ({lo} + i)) ({sector}Mode ⟨{lo} + i, by omega⟩) = true := by
  cega [fast, batch := 20]

end NavierStokes.Nonuniqueness.Ball
"""


def refine_collector():
    imports = "".join(
        f"public import NavierStokes.Nonuniqueness.Ball.RefinedRoots.{SECTORS[sec][2]}S{s}\n"
        for sec in SECTORS for s in range((SECTORS[sec][0] + REFINE - 1) // REFINE))
    out = HEADER + imports + """
/-!
# The refined roots of both sectors

`evenRefinedRootCheck` and `oddRefinedRootCheck` join the shards: every mode of the radial tables
passes `refinedRootCheck` at its position.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball
"""
    for sec in SECTORS:
        n, eps, cap = SECTORS[sec]
        k = (n + REFINE - 1) // REFINE
        out += f"""
{_doc(f'All {n} {sec} radial modes pass the refined root check{", including its special zero-root mode" if sec == "odd" else " against their basis-mode specifications"}.')}theorem {sec}RefinedRootCheck (i : Fin {n}) :
    refinedRootCheck ({sec}RadialMode i) ({sec}Mode i) = true := by
  obtain ⟨i, hi⟩ := i
"""
        for s in range(k):
            lo = s * REFINE
            size = min(REFINE, n - lo)
            cond = f"i < {lo + size}"
            body = (f"have h := {sec}RefinedRootCheckS{s} ⟨i - {lo}, by omega⟩\n"
                    f"    simp only [show {lo} + (i - {lo}) = i by omega] at h\n    exact h")
            if s < k - 1:
                out += f"  by_cases h{s} : {cond}\n  · {body}\n"
            else:
                out += f"  {body.replace(chr(10) + '    ', chr(10) + '  ')}\n"
    out += "\nend NavierStokes.Nonuniqueness.Ball\n"
    return out


def write_refined(root):
    d = os.path.join(root, "NavierStokes/Nonuniqueness/Ball/RefinedRoots")
    os.makedirs(d, exist_ok=True)
    for sec in SECTORS:
        n = SECTORS[sec][0]
        for s in range((n + REFINE - 1) // REFINE):
            with open(os.path.join(d, f"{SECTORS[sec][2]}S{s}.lean"), "w") as f:
                f.write(refine_shard(sec, s))
    with open(os.path.join(root, "NavierStokes/Nonuniqueness/Ball/RefinedRootChecks.lean"),
              "w") as f:
        f.write(refine_collector())


write_refined(sys.argv[1])
