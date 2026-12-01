/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.Decay
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Whole-space Lebesgue integrability of the reconstructed profile

The nonsingular inverse-radius majorant gives `Lᵖ` for every finite `p > 3`.
Continuity and global boundedness also give `L∞`. In particular, the actual
background supplies the whole-space `L⁴` transport coefficient; its slower
inverse-radius tail does not imply global `L²` membership.
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile

open MeasureTheory Filter
open scoped ENNReal Topology

/-- Every positive-scale candidate belongs to every finite whole-space `Lᵖ` with `p > 3`. -/
theorem CandidateCoefficients.memLp_cartesianVelocity {M L : ℕ}
    (B : CandidateCoefficients M L) (hscale : 0 < B.scale) {p : ℝ≥0∞}
    (hp : 3 < p.toReal) : MemLp B.cartesianVelocity p volume := by
  obtain ⟨C, hC, hbound⟩ := B.exists_one_add_norm_bound_cartesianVelocity hscale
  exact PDE.Analysis.Radial.memLp_of_one_add_norm_pow_bound
    B.continuous_cartesianVelocity.aestronglyMeasurable hC (k := 1)
    (Eventually.of_forall fun x ↦ by simpa only [pow_one] using hbound x)
    (by rw [finrank_euclideanSpace_fin]; push_cast; linarith)

end NavierStokes.SpectralProfile
