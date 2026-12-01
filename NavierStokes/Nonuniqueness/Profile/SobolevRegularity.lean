/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.LocalLipschitz
public import PDE.Spaces.Sobolev.Calculus.LocalLipschitz
public import PDE.Spaces.Sobolev.Calculus.Divergence.FirstOrder

/-!
# Sobolev background fields from the exact coefficient candidate

Every component of the Cartesian reconstruction is locally `W¹ᵖ`, including
`p = ∞`. On every bounded open domain these components admit Sobolev graph
representatives, without requiring a classical derivative at the origin.
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile

open SobolevSpace SobolevSpace.GraphSpace MeasureTheory
open scoped ENNReal Sobolev

/-- Every reconstructed Cartesian component is locally `W¹ᵖ` through the origin. -/
theorem CandidateCoefficients.isLocallyWkpOn_cartesianVelocity_component {M L : ℕ}
    (B : CandidateCoefficients M L) (p : ℝ≥0∞) (i : Fin 3) :
    IsLocallyWkpOn 1 p Set.univ (fun x ↦ B.cartesianVelocity x i) := by
  apply isLocallyWkpOn_of_locallyLipschitz
  exact (EuclideanSpace.proj i : ℝ^3 →L[ℝ] ℝ).lipschitzWith.locallyLipschitz.comp
    B.locallyLipschitz_cartesianVelocity

end NavierStokes.SpectralProfile
