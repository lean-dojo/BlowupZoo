#!/usr/bin/env python3
"""Shard modules of the kernel checks of the gradient column sums.

Writes Profile/Certificates/GradientRadialColumns<k>.lean (radial output columns j <= 150, check
gradientRadialColumnCheck) and GradientSwirlColumns<k>.lean (swirl output columns l < 150, check
gradientSwirlColumnCheck), one cega [fast, batch := 1] batch per column. The ranges follow the
measured kernel cost of a column (radial 2.8 + 1.2 (150 - j) / 150 s, swirl 1.45 s) and a budget
per module. Usage: generate-column-shards.py [--write] [--budget SECONDS] (default: check the
files).
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "..", "..", "Profile", "Certificates")
BUDGET = float(sys.argv[sys.argv.index("--budget") + 1]) if "--budget" in sys.argv else 34.0


def radial_cost(j):
    return 2.8 + 1.2 * (150 - j) / 150


def shards(count, cost):
    out, start, total = [], 0, 0.0
    for c in range(count):
        if c > start and total + cost(c) > BUDGET:
            out.append((start, c - start))
            start, total = c, 0.0
        total += cost(c)
    out.append((start, count - start))
    if len(out) > 1 and total < 0.4 * BUDGET:
        (s0, n0), (s1, n1) = out[-2], out[-1]
        out[-2:] = [(s0, n0 + n1)]
    return out


HEADER = """/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.GradientColumnSums
public import CAS.Numerics.Tactic
meta import NavierStokes.Nonuniqueness.Profile.GradientColumnSums
"""


def module(kind, k, start, count):
    check = f"gradient{kind}ColumnCheck"
    name = f"{check}_{k}"
    words = {"Radial": "radial output columns", "Swirl": "swirl output columns"}[kind]
    return HEADER + f"""
/-!
# Gradient column sums, {words} {start} to {start + count - 1}

The kernel recomputes the weighted sums of the cells of these columns and compares them with the
stored ones (`{check}`, one column per check).
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open CAS.Numerics

private theorem {name}_fin (c : Fin {count}) :
    {check} (c + {start}) = true := by
  revert c
  cega [fast, batch := 1]

/-- For {kind.lower()} output columns `{start} ≤ c < {start + count}`, the stored signed
`1200`-bit integers equal `∑ i < 1203, |cell(e,c,i)| i^a` for `a < 3` and
`{5 if kind == "Radial" else 3}` entries: {"`(0,0), (1,0), (0,1), (1,1), (2,2)`" if kind == "Radial" else "`(2,0), (0,2), (1,2)`"}.
The angular output frequency is `{ "2c" if kind == "Radial" else "2c + 1" }` and the radial frequency is `2i`. -/
theorem {name} {{c : ℕ}} (h₁ : {start} ≤ c) (h₂ : c < {start + count}) :
    {check} c = true := by
  have h := {name}_fin ⟨c - {start}, by omega⟩
  simp only at h
  rwa [Nat.sub_add_cancel h₁] at h

end NavierStokes.SpectralProfile
"""


def join(plan):
    imports = "".join(
        f"public import NavierStokes.Nonuniqueness.Profile.Certificates."
        f"Gradient{kind}Columns{k}\n" for kind, ranges in plan.items() for k in range(len(ranges)))
    out = f"""/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

{imports}
/-!
# The gradient column checks of all output columns

Every radial output column `j ≤ 150` and every swirl output column `l < 150` passes its check
(`gradientRadialColumnCheck_all`, `gradientSwirlColumnCheck_all`), joined from the shard
modules.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile
"""
    for kind, total in (("Radial", 151), ("Swirl", 150)):
        ranges = plan[kind]
        out += f"""
/-- All `{total}` {kind.lower()} output columns have their stored integer moments equal to
`∑ i < 1203, |cell(e,c,i)| i^a`, for all `a < 3` and `{5 if kind == "Radial" else 3}` entries.
The entries are {"`(0,0), (1,0), (0,1), (1,1), (2,2)`" if kind == "Radial" else "`(2,0), (0,2), (1,2)`"}, with angular frequency
`{ "2c" if kind == "Radial" else "2c + 1" }`; the stored sums use signed `1200`-bit slots. -/
theorem gradient{kind}ColumnCheck_all {{c : ℕ}} (hc : c < {total}) :
    gradient{kind}ColumnCheck c = true := by
"""
        for k, (start, count) in enumerate(ranges):
            last = k == len(ranges) - 1
            if not last:
                out += f"  by_cases h{k} : c < {start + count}\n"
                out += f"  · exact gradient{kind}ColumnCheck_{k} (by omega) h{k}\n"
            else:
                out += f"  exact gradient{kind}ColumnCheck_{k} (by omega) (by omega)\n"
    out += "\nend NavierStokes.SpectralProfile\n"
    return out


def main():
    plan = {"Radial": shards(151, radial_cost), "Swirl": shards(150, lambda c: 1.45)}
    files = {}
    for kind, ranges in plan.items():
        for k, (start, count) in enumerate(ranges):
            files[f"Gradient{kind}Columns{k}.lean"] = module(kind, k, start, count)
        print(kind, len(ranges), "modules:", ranges)
    files["GradientColumnChecks.lean"] = join(plan)
    stale = []
    for name, text in files.items():
        path = os.path.join(OUT, name)
        if "--write" in sys.argv:
            with open(path, "w") as f:
                f.write(text)
        elif not os.path.exists(path) or open(path).read() != text:
            stale.append(name)
    if "--write" in sys.argv:
        print("wrote", len(files), "modules")
    elif stale:
        print("modules differ from the plan:", stale)
        sys.exit(1)
    else:
        print("all", len(files), "modules agree with the plan")


if __name__ == "__main__":
    main()
