# generator of the norm checks of the refined candidate and the trapezoid sum check
import sys
import os
HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.join(HERE, *(['..'] * 7))
BOUNDS = os.environ.get('RESIDUAL_BOUNDS', os.path.join(HERE, 'bounds'))
P = "NavierStokes/Nonuniqueness/Profile/Certificates"
PROG = "NavierStokes.Nonuniqueness.Profile.RefinedResidualProgram"
RANGES = [(0, 3), (3, 3), (6, 3), (9, 3), (12, 3), (15, 3), (18, 3), (21, 3), (24, 2)]
HDR = """/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module
"""
def shard(k, st, c):
    extra = ""
    if False:
        extra = """
/-- For all `26` factors, the product of the radial and angular weight sums is at most
`refinedDeltaBound t`: `150` angular weights and `1200` radial weights (`1201` for polar factors).
These are integer products; their factor-table normalization is `2^(residualNormShift t)`,
with shift `600` for `t < 15` and `0` otherwise. -/
theorem refinedDeltaBounds_check : RangeAll (fun t : Fin 26 ↦
    residualNormDelta 1200 t ≤ refinedDeltaBound t) 0 26 := by
  unfold RangeAll
  cega [fast, batch := 26]
"""
    return f"""{HDR}
public import {PROG}
public import CAS.Numerics.Tactic
meta import {PROG}

/-!
# Norm bounds of the factors {st} to {st + c - 1} of the refined candidate

The weighted sums of the absolute data slots of these factor tables are at most the stored
bounds (`cega [fast]`, one kernel declaration per factor).
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open CAS.Numerics

/-- For factors `{st} ≤ t < {st + c}`, the weighted absolute sum of the refined `224`-bit
coefficient numerators, with weights `residualNormWeightβ t` and `residualNormWeightθ t`, is at
most `refinedNormBound t`. There are `150` angular columns and `1200` rows (`1201` for polar
factors `8 ≤ t < 15`). A factor-norm upper bound is obtained by dividing this numerator by
`2^(120 + residualNormShift t)`, with shift `600` for `t < 15` and `0` otherwise. -/
theorem refinedNormBounds_range{k} : RangeAll (fun t : Fin 26 ↦
    residualNormNumerator 1200 refinedRadialRow refinedPolarRow refinedSwirlRow refinedPressureRow
      t ≤ refinedNormBound t) {st} {c} := by
  unfold RangeAll
  cega [fast, batch := 1]
{extra}
end NavierStokes.SpectralProfile
"""
if __name__ == "__main__":
    root = sys.argv[1]
    for k, (st, c) in enumerate(RANGES):
        open(f"{root}/{P}/RefinedResidualNorms{k}.lean", "w").write(shard(k, st, c))
    open(f"{root}/{P}/RefinedResidualDeltas.lean", "w").write(f"""{HDR}
public import {PROG}
public import CAS.Numerics.Tactic
meta import {PROG}

/-!
# Weight sums of the factors of the refined candidate

The products of the weight sums of the 26 factors are at most the stored bounds (`cega [fast]`).
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open CAS.Numerics

/-- For all `26` factors, the product of the radial and angular weight sums is at most
`refinedDeltaBound t`: `150` angular weights and `1200` radial weights (`1201` for polar factors).
These are integer products; their factor-table normalization is `2^(residualNormShift t)`,
with shift `600` for `t < 15` and `0` otherwise. -/
theorem refinedDeltaBounds_check : RangeAll (fun t : Fin 26 ↦
    residualNormDelta 1200 t ≤ refinedDeltaBound t) 0 26 := by
  unfold RangeAll
  cega [fast, batch := 1]

end NavierStokes.SpectralProfile
""")
