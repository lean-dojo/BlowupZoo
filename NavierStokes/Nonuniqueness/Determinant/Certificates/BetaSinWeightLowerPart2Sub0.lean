/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Determinant.BetaSinWeightData
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.Determinant.BetaSinWeightData -- shake: keep

/-!
# The stored lower sine-weight bounds at the `β` nodes 1205 to 1355

Each stored lower bound in this range equals its definition from the stored cosines and is positive,
checked with `cega [fast]`. Written by `Computation/Determinant/kernel-split-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- For nodes `1205 ≤ n < 1356`, the stored lower sine-weight numerators `betaWeightLower n`, with
denominator `1806 * 2^100`, equal `sinWeightLower 1806 100 betaCosWord n` and are positive. -/
theorem betaWeightLower_range2_sub0 :
    RangeAll (fun n : Fin 1807 ↦ betaWeightLower n = sinWeightLower 1806 100 betaCosWord n ∧
      0 < betaWeightLower n)
      1205 151 := by
  unfold RangeAll
  cega [fast, batch := 16]

end NavierStokes.Nonuniqueness.Determinant
