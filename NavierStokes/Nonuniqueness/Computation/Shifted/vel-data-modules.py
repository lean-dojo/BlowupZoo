#!/usr/bin/env python3
"""Write the velocity data modules of a shifted family.

For the family TAG (`Lower`, `Upper`) of `Eigenvalue/Shifted/TAG/`, whose kernel of the ball cross
integrals is `velKernel` (`TAG/VelKernel.lean`: the energy data rows of the family in the residual
kernel of the route):

- `TAG/VelBudget/K{k}P{q}.lean`, `k < 3`, `q < 5`: the kernel check of the budgets of the velocity
  series of the component `k` for the fields `5q` to `5q + 4` (`Determinant.velFieldOk` on the
  absolute columns `velColSum velKernel k`, about 25 s each);
- `TAG/VelData.lean`: the check of the sums of the data rows and `isVelData`, the hypothesis
  `Determinant.IsVelData velKernel family.fieldN` of the ball cross integrals.

Usage (from the repository root):
  python3 NavierStokes/Nonuniqueness/Computation/Shifted/vel-data-modules.py --tag TAG
"""
import argparse
from pathlib import Path

HDR = """/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

"""
ap = argparse.ArgumentParser()
ap.add_argument('--tag', required=True, choices=['Lower', 'Upper'])
tag = ap.parse_args().tag
low = tag.lower()
M = f'NavierStokes.Nonuniqueness.Eigenvalue.Shifted.{tag}'
NS = f'NavierStokes.Nonuniqueness.Shifted.{tag}'
out = Path('NavierStokes/Nonuniqueness/Eigenvalue/Shifted') / tag
(out / 'VelBudget').mkdir(parents=True, exist_ok=True)
for k in range(3):
    for q in range(5):
        (out / 'VelBudget' / f'K{k}P{q}.lean').write_text(HDR + f"""\
public import NavierStokes.Nonuniqueness.Determinant.OddBallVelTablesSpec
public import {M}.VelKernel

/-!
# The budgets of the velocity series of the {low} family: component `{k}`, fields `{5 * q}` to \
`{5 * q + 4}`

Checked in the kernel. Written by `Computation/Shifted/vel-data-modules.py`.
-/

@[expose] public section

namespace {NS}

open NavierStokes.Nonuniqueness.Determinant

/-- The budgets of the component `{k}` for the fields `{5 * q}` to `{5 * q + 4}`. -/
theorem velBudget{k}_check_part{q} :
    ∀ j : Fin 5, velFieldOk (velColSum velKernel {k}) {k} (5 * {q} + j) = true := by
  decide +kernel

end {NS}
""")
imps = "".join(f"public import {M}.VelBudget.K{k}P{q}\n" for k in range(3) for q in range(5))
checks = "\n".join(f"""
/-- The budgets of the component `{k}`. -/
theorem velBudget{k}_check : velBudgetOk (velColSum velKernel {k}) {k} = true :=
  velBudgetOk_of_parts fun q hq ↦ by
    interval_cases q
    exacts [{", ".join(f"velBudget{k}_check_part{q}" for q in range(3))},
      {", ".join(f"velBudget{k}_check_part{q}" for q in range(3, 5))}]""" for k in range(3))
(out / 'VelData.lean').write_text(HDR + f"""public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.VelData
{imps}
/-!
# The velocity data of the {low} family

The sums of the data rows of the kernel `velKernel` (`velSums_eq`), the budgets of its velocity
series (`velBudget*_check`, from the checks of `VelBudget/K*P*`) and **`isVelData`**: the kernel
holds the velocity data of the stored fields of the family. Written by
`Computation/Shifted/vel-data-modules.py`.
-/

@[expose] public section

namespace {NS}

open CAS.Numerics NavierStokes.Nonuniqueness.Determinant

/-- The stored sums of the data rows. -/
theorem velSums_eq : ∀ src < 3, velSums src = listRowSum (velRows energyDataTable src) := by
  decide +kernel
{checks}

/-- **The kernel of the ball cross integrals holds the velocity data of the family.** -/
theorem isVelData : IsVelData velKernel family.fieldN :=
  isVelData_velKernelOf isDataTable velSums_eq fun k hk ↦ by
    interval_cases k
    exacts [velBudget0_check, velBudget1_check, velBudget2_check]

end {NS}
""")
print('wrote', out)
