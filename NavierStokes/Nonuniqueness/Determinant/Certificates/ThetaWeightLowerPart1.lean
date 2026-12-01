/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.ResidualWeights
public import CAS.Numerics.SinWeightLowerBounds
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import CAS.Numerics.SinWeightLowerBounds -- shake: keep
meta import NavierStokes.Nonuniqueness.Profile.ResidualWeights -- shake: keep

/-!
# Lower bounds of the sine weights of the residual rule, nodes 307 to 612

At each node of this range the lower bound `sinWeightLower` from the stored cosines is at least
`5 · 10^26` times twice the trapezoid factor, checked with `cega [fast]`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics NavierStokes.SpectralProfile

/-- At residual θ-nodes 307 through 612, the 100-bit lower sine-rule weight numerator is at least
`5*10^26` times the doubled trapezoid factor, including the final endpoint. -/
theorem thetaWeightLower_range1 :
    RangeAll (fun n : Fin 613 ↦ 500000000000000000000000000 * trapezoidDouble 612 n ≤
      sinWeightLower 612 100 thetaCosWord n) 307 306 := by
  unfold RangeAll
  cega [fast, batch := 16]

end NavierStokes.Nonuniqueness.Determinant
